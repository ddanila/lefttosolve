// Offline experiment, using the public Left to Solve scoring types. No network or writes.
import type { Credit, EscrowRow, World } from "@/lib/ledgercore"
import type { Solved } from "@/lib/db"

type Origin = { handle: string, pr: number }
type Witness = Origin | { handle: string, receipt: number }
type Branch = {
  reduction: string
  split: Origin
  steps: ((Witness | { closed: Branch }) & { points: number })[]
}
export type Review = Branch & { direct: Origin }
type Prices = ReadonlyMap<string, { reduction: string, points: number }>
const pull = (n: number) => "https://github.com/lefttosolve2/open-math-agents/pull/" + n
const positive = (n: number) => Number.isSafeInteger(n) && n > 0

// Supply the raw database first solves before escrow, never /api/solved or
// pending submissions. Each decision applies to a whole top-level reduction.
// A direct winner is required. Don't decide how to pay a new root closure.
export function reviewedWorld(base: World, rows: readonly Solved[], prices: Prices,
                              reviews: readonly Review[] = []): World {
  if (!Array.isArray(reviews as unknown) || !reviews.length || !base.splits || !rows.length) return base
  const splits = [...base.splits()]
  const released = new Set<string>()
  const pay = new Set<string>()
  const table = base.escrowTable()
  if (Array.from(reviews).some(r => !r || typeof r.reduction !== "string")) return base
  const byId = new Map<string, Solved | null>()
  const bySource = new Map<string, string>()
  const bySplit = new Map<string, number>()
  for (const p of prices.values()) bySplit.set(p.reduction, (bySplit.get(p.reduction) ?? 0) + 1)
  for (const row of rows) {
    if (!row || typeof row.pr_url !== "string") return base
    const source = row.pr_url.split("#")[0]
    bySource.set(source, bySource.has(source) ? "" : row.problem_id)
    byId.set(row.problem_id, byId.has(row.problem_id) ? null : row)
  }

  function proof(id: string, who: Witness, points: number, since = 0) {
    const ledger = base.firsts.get(id)
    const db = byId.get(id)
    if (!who || typeof who !== "object" || !positive(points) || db === null || !who.handle) return false
    const viaPR = "pr" in who
    if (viaPR) {
      if (!ledger?.first || !positive(who.pr) || "receipt" in who) return false
    } else if (ledger || !db || !positive(who.receipt)) return false
    const receipt = viaPR ? "" : "https://lefttosolve.com/r/" + who.receipt + "#"
    const url = viaPR ? pull(who.pr) : receipt + "proofs/" + id + ".lean"
    if ((bySource.get(url.split("#")[0]) ?? id) !== id) return false
    const ok = (s: Solved) => s.problem_id === id && s.polarity === "proof" &&
      s.handle === who.handle && s.pr_url === url && s.agent !== "reduction" &&
      Date.parse(s.created_at) >= since
    if (ledger && (!ok(ledger) || ledger.points + (ledger.held ?? 0) !== points)) return false
    return !db || (ok(db) && db.points === points)
  }

  // A nested branch qualifies only if the ledger *already* recognized
  // its closure. No new closure or first solve can come from this review.
  function branch(target: string, plan: Branch, since: number, found: Map<string, string[]>,
                  depth: number): boolean {
    if (!plan || typeof plan !== "object" || depth >= 100 || !Number.isFinite(since)) return false
    const id = plan.reduction
    if (typeof id !== "string" || found.has(id) || !id.startsWith(target + ".R") ||
        !/^\.R[1-3]$/.test(id.slice(target.length))) return false
    const split = splits.find(r => r.id === id)
    if (!split || split.target !== target || split.settled || !plan.split || !positive(plan.split.pr) ||
        split.handle !== plan.split.handle || split.pr_url !== pull(plan.split.pr)) return false
    const { steps } = split
    if (!Array.isArray(plan.steps) || steps.length !== plan.steps.length || steps.length < 2 ||
        steps.length > 4 || bySplit.get(id) !== steps.length ||
        base.compensation?.some(c => steps.includes(c.problem))) return false
    if (!table.some(([r, n, paid]) => r === id && n === steps.length && !paid)) return false
    const notice = base.events.get(split.handle.toLowerCase())?.find(e =>
      e.kind === "reduced" && e.problem_id === target && e.pr === split.pr_url)
    const created = Date.parse(notice?.created_at ?? "")
    if (!(created >= since)) return false
    found.set(id, steps)
    let total = 0
    for (const [k, step] of steps.entries()) {
      const expected = plan.steps[k]
      const price = prices.get(step)
      if (!expected || typeof expected !== "object" || step !== id + ".H" + (k + 1) ||
          price?.reduction !== id || !positive(price.points) || price.points !== expected.points) return false
      total += price.points
      if ("closed" in expected) {
        if ("pr" in expected || "receipt" in expected || "handle" in expected ||
            !branch(step, expected.closed, created, found, depth + 1)) return false
      } else {
        if (depth && "receipt" in expected) return false
        if (!proof(step, expected, price.points, created)) return false
      }
    }
    if (!depth) return true
    const winner = base.firsts.get(target)
    const mirror = byId.get(target)
    if (!winner?.first || mirror === null || (bySource.get(split.pr_url) ?? target) !== target) return false
    const children = steps.map(s => base.firsts.get(s)!)
    const closedAt = Math.max(...children.map(r => Date.parse(r.created_at)))
    const names = [...new Set(children.map(r => r.handle))].sort()
    if (Date.parse(winner.created_at) !== closedAt) return false
    const amount = Math.max(1, Math.floor(total / 10))
    const matches = (r: Solved) => r.problem_id === target && r.polarity === "proof" &&
      r.handle === split.handle && r.agent === "reduction" && r.pr_url === split.pr_url + "#closed" &&
      Date.parse(r.created_at) >= closedAt && Array.isArray(r.contributors) &&
      r.contributors.length === names.length && names.every((name, i) => r.contributors![i] === name)
    if (!matches(winner) || winner.points + (winner.held ?? 0) !== amount) return false
    return !mirror || (matches(mirror) && mirror.points === amount)
  }

  for (const check of reviews) {
    const id = check.reduction
    if (reviews.filter(r => r.reduction === id).length !== 1) continue
    const target = splits.find(r => r.id === id)?.target
    if (!target || prices.has(target) || /\.R\d+\.H\d+$/.test(target) ||
        !check.direct || !positive(check.direct.pr) ||
        !proof(target, check.direct, base.firsts.get(target)?.points ?? 0)) continue
    const found = new Map<string, string[]>()
    if (!branch(target, check, 0, found, 0)) continue
    if (!check.steps.some(w => "receipt" in w) || !check.steps.some(w => "pr" in w)) continue
    for (const [key, steps] of found) {
      released.add(key)
      for (const step of steps) pay.add(step)
    }
  }
  if (!released.size) return base

  // Keep the original world reusable. No credit, closure, event or solver is
  // added. Only the explicitly checked branches in the review are released.
  const paid = new Map<Credit, Credit>()
  for (const c of base.credits) {
    if (c === base.firsts.get(c.problem_id) && pay.has(c.problem_id) && c.held) {
      const { held, ...credit } = c
      paid.set(c, { ...credit, points: held })
    }
  }
  const replace = (c: Credit) => paid.get(c) ?? c
  return {
    ...base,
    credits: base.credits.map(replace),
    firsts: new Map([...base.firsts].map(([id, c]) => [id, replace(c)])),
    byHandle: new Map([...base.byHandle].map(([k, credits]) => [k, credits.map(replace)])),
    held: s => s.polarity === "proof" && pay.has(s.problem_id) ? false : base.held(s),
    escrowTable: () => base.escrowTable().map((r): EscrowRow =>
      released.has(r[0]) ? [r[0], r[1], 1, r[3]] : r),
  }
}
