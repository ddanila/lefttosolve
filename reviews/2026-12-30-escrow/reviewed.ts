// Offline experiment, using the public Left to Solve scoring types. No network or writes.
import type { Credit, EscrowRow, World } from "@/lib/ledgercore"
import type { Solved } from "@/lib/db"

type Origin = { handle: string, pr: number }
type Witness = Origin | { handle: string, receipt: number }
export type Review = {
  reduction: string
  split: Origin
  direct: Origin
  steps: (Witness & { points: number })[]
}
type Prices = ReadonlyMap<string, { reduction: string, points: number }>
const pull = (n: number) => "https://github.com/lefttosolve2/open-math-agents/pull/" + n
const positive = (n: number) => Number.isSafeInteger(n) && n > 0

// Supply the raw database first solves before escrow, never /api/solved or
// pending submissions. Each decision applies to a whole top-level reduction.
// A direct winner is required. Don't decide how to pay a new root closure.
export function reviewedWorld(base: World, rows: readonly Solved[], prices: Prices,
                              reviews: readonly Review[] = []): World {
  if (!reviews.length || !base.splits || !rows.length) return base
  const splits = [...base.splits()]
  const released = new Set<string>()
  const pay = new Set<string>()
  const table = base.escrowTable()
  if (reviews.some(r => !r || typeof r.reduction !== "string")) return base
  const byId = new Map<string, Solved | null>()
  const bySource = new Map<string, string>()
  const bySplit = new Map<string, number>()
  for (const p of prices.values()) bySplit.set(p.reduction, (bySplit.get(p.reduction) ?? 0) + 1)
  for (const row of rows) {
    if (typeof row.pr_url !== "string") return base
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

  for (const check of reviews) {
    const id = check.reduction
    if (reviews.filter(r => r.reduction === id).length !== 1) continue
    const split = splits.find(r => r.id === id)
    if (!split || split.settled || !check.split || !positive(check.split.pr) ||
        split.handle !== check.split.handle || split.pr_url !== pull(check.split.pr)) continue
    const { target, steps } = split
    if (!Array.isArray(check.steps) || Array.from(check.steps).some(s => !s || typeof s !== "object")) continue
    if (prices.has(target) || /\.R\d+\.H\d+$/.test(target) ||
        steps.length !== check.steps.length || steps.length < 2 || steps.length > 4) continue
    if (!table.some(([r, n, paid]) => r === id && n === steps.length && !paid)) continue
    const notice = base.events.get(split.handle.toLowerCase())?.find(e =>
      e.kind === "reduced" && e.problem_id === target && e.pr === split.pr_url)
    if (!notice) continue
    const since = Date.parse(notice.created_at)
    if (!proof(target, check.direct, base.firsts.get(target)?.points ?? 0)) continue
    if (!check.steps.some(w => "receipt" in w) || !check.steps.some(w => "pr" in w)) continue
    if (bySplit.get(id) !== steps.length) continue
    if (base.compensation?.some(c => steps.includes(c.problem))) continue
    if (!steps.every((step, k) => {
      const price = prices.get(step)
      return step === id + ".H" + (k + 1) && price?.reduction === id &&
        price.points === check.steps[k].points && proof(step, check.steps[k], price.points, since)
    })) continue
    released.add(id)
    for (const step of steps) pay.add(step)
  }
  if (!released.size) return base

  // Keep the original world reusable. No credit, closure, event or solver is
  // added. Never propagate a reviewed exception into a nested reduction.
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
