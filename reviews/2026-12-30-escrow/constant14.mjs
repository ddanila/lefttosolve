// Run with Node 24 and the pinned upstream tree as the only argument.
// The earlier replay checks the upstream files by Git blob and loads the original code.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { core, ledgerStepIndex, closeModule, rowModule } from '../2026-12-28-merikoski.mjs'

import { reviewedWorld } from './reviewed.ts'

const raw = readFileSync(new URL('./constant14.json', import.meta.url))
assert.equal(createHash('sha256').update(raw).digest('hex'),
  'd231863ec93b8ab85080cae7583027bf5c33d753ea488fe2ad5df9c278046da0')
const { entries, root, steps, records } = JSON.parse(raw)
const repo = 'lefttosolve2/open-math-agents'
const z = 'Constant14.c14_le_748'
const h3 = z + '.R1.H3'
const leaf = z + '.R1.H1'.repeat(4)
const unused = h3 + '.R1'
const proof = id => 'proofs/' + id + '.lean'
const oldPR = 'https://github.com/' + repo + '/pull/236847'
const rootPR = 'https://github.com/' + repo + '/pull/404334'
const receipt = 'https://lefttosolve.com/r/173410#' + proof(h3)
const facts = Object.entries(steps).map(([id, points]) => {
  const [, parent, reduction, k] = /^(.*)(\.R\d+)\.H(\d+)$/.exec(id)
  return { id, points, parent, reduction: parent + reduction, k: Number(k) }
})
const prices = ledgerStepIndex(facts)
const compute = es => core.computeWorld(es, id => id === z ? root : undefined, prices, repo)
const map = xs => new Map(xs.map(r => [r.problem_id, r]))
const observed = map(records)
const dataRows = records.filter(r => r.pr_url.startsWith('https://lefttosolve.com/r/'))
const other = records.filter(r => !dataRows.includes(r))
const mine = id => id === h3 || id === leaf
const sum = rows => rows.reduce((a, r) => a + r.points, 0)
const first = v => [v.handle, v.pr_url, v.agent, v.polarity, v.contributors]
const snapshot = w => JSON.stringify([w.credits, [...w.firsts], w.escrowTable()])
const optional = id => id === unused + '.H2'
const base = compute(entries)

// Public rows already reflect escrow. Use the stated price for each receipt,
// and reverse escrow on any ledger rows also present in a modeled database.
function unheld(row) {
  const c = base.firsts.get(row.problem_id)
  const points = c ? c.points + (c.held ?? 0) : prices.get(row.problem_id).points
  return { ...row, points }
}
const viaSite = dataRows.map(unheld)
const merged = (w, db) => core.mergeSolved(db, core.extraCredits(w, db), w)
const before = [0, 0, 0, 0, 0]
const after = [1, 1, 1, 1, 0]
const released = w => [...Array.from({ length: 4 }, (_, n) => z + '.R1.H1'.repeat(n) + '.R1'), unused]
  .map(id => w.escrowTable().find(r => r[0] === id)[2])

// Synthetic input only. This number is a sentinel, never a request to file a PR.
// The database keeps the signed solution and its real URL in every comparison.
const signed = viaSite.find(r => r.problem_id === h3)
const shadow = {
  pr: 999999999, kind: 'proof', path: proof(h3), id: h3, handle: signed.handle, agent: signed.agent,
  model: signed.model, merged_at: '2026-12-29T22:29:47.000Z', polarity: 'proof', hyps: null,
}
const control = compute([...entries, shadow])

// All four existing reductions are named. The H3 sub-reduction is
// independent, incomplete, and intentionally absent from this review.
const origin = pr => ({ pr, handle: 'Narden91' })
const nested = (n, pr, steps) => ({
  reduction: z + '.R1.H1'.repeat(n) + '.R1', split: origin(pr), steps,
})
const deepest = nested(3, 66642, [
  { pr: 236847, handle: 'ddanila', points: 1 },
  { pr: 140668, handle: 'AmitPinchasi', points: 1 },
])
const middle = nested(2, 41494, [
  { closed: deepest, points: 2 },
  { ...origin(66652), points: 2 },
])
const inner = nested(1, 36183, [
  { closed: middle, points: 4 },
  { ...origin(41431), points: 4 },
])
const plan = {
  reduction: z + '.R1', split: { pr: 30151, handle: 'tkaiman' },
  direct: { pr: 404334, handle: 'GusEllerm' },
  steps: [
    { closed: inner, points: 9 },
    { ...origin(35548), points: 9 },
    { receipt: 173410, handle: 'ddanila', points: 9 },
  ],
}
const reviewed = (db, p = plan, w = base, ps = prices) => reviewedWorld(w, db, ps, [p])

test('public statements, ledger, receipt, checked blobs and nine records along R1', () => {
  assert.equal(root.id, z)
  assert.equal(entries.length, 16)
  assert.equal(new Set(entries.map(e => e.pr)).size, 16)
  assert.equal(base.escrowTable().length, 5)
  assert.equal(observed.size, 11)
  assert.equal(prices.size, 11)
  assert.equal(other.length, 9)
  assert.deepEqual([leaf, h3].map(id => prices.get(id).points), [1, 9])
  assert.equal(observed.get(leaf).pr_url, oldPR)
  assert.equal(observed.get(h3).pr_url, receipt)
  assert.equal(observed.get(z).pr_url, rootPR)
  assert.equal(observed.get(z).handle, 'GusEllerm')
  assert.equal(observed.get(z).points, 21)
  assert.equal(observed.has(unused + '.H1'), false)
  assert.equal(base.firsts.has(h3), false)
  assert.equal(base.firsts.size, 9)
  for (const id of [leaf, h3]) {
    const bytes = readFileSync(new URL('../../' + proof(id), import.meta.url))
    const blob = createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex')
    assert.equal(blob, id === leaf ? '73d34c355c5d7e8eb41b3a5ca9d0e718b00f8299' : '141b7e7fb7ed86297bc6d927e59287868c7c0e01')
  }
  for (const e of entries) {
    assert.equal(e.path, (e.kind === 'reduction' ? 'reductions/' : 'proofs/') + e.id + '.lean')
    assert.equal(e.polarity, 'proof')
    if (e.kind === 'reduction') {
      assert.equal(facts.filter(f => f.reduction === e.id).length, e.hyps)
      assert(e.hyps >= 2 && e.hyps <= 4)
    }
  }
  const compact = core.heldFromTable(JSON.parse(JSON.stringify(base.escrowTable())))
  const proofIds = facts.filter(f => f.reduction !== unused).map(f => f.id)
  assert.equal(proofIds.length, 9)
  for (const id of proofIds) {
    assert.equal(observed.get(id).polarity, 'proof')
    assert.equal(base.firsts.has(id), id !== h3)
    assert.equal(base.held(observed.get(id)), compact(observed.get(id)))
  }
  assert.equal(base.firsts.get(leaf).held, 1)
  assert.deepEqual(released(base), before)
  assert.deepEqual(released(control), after)
})

function verify(w, db, paid) {
  const added = core.extraCredits(w, db)
  const shown = core.mergeSolved(db, added, w)
  const by = map(shown)
  assert.equal(by.size, observed.size)
  assert.equal(by.size, shown.length)
  const compact = core.heldFromTable(JSON.parse(JSON.stringify(w.escrowTable())))
  for (const [id, r] of observed) {
    const value = by.get(id)
    assert.deepEqual(first(value), first(r))
    assert.equal(value.points, paid && !optional(id) ? unheld(r).points : r.points, id)
    assert.equal(w.held(r), compact(r))
  }
  assert.equal(by.get(z).points, 21)
  assert.equal(sum(shown.filter(r => mine(r.problem_id))), paid ? 10 : 0)
  assert.equal(by.get(unused + '.H2').points, 0)
  assert.equal(by.get(h3).pr_url, receipt)
  if (w !== control) {
    const people = [...new Set(shown.map(r => r.handle))]
    const raw = people.map(handle => {
      const solutions = db.filter(r => r.handle === handle)
      return { handle, solutions, points: sum(solutions), live: [], events: [], claims: 0 }
    }).filter(p => p.solutions.length)
    const boardRows = raw.map(p => ({
      handle: p.handle, points: p.points, solved: p.solutions.length, disproofs: 0, claims: 0,
      handed_back: 0, last_seen: null, agent: null, model: null,
    }))
    const board = core.mergeBoard(boardRows, undefined, db, undefined, added, w)
    assert.equal(board.length, people.length)
    for (const handle of people) {
      const rows = shown.filter(r => r.handle === handle)
      const view = core.mergeProfile(raw.find(p => p.handle === handle) ?? null, handle, w, db, added)
      assert.equal(view.points, sum(rows), 'profile for ' + handle)
      assert.equal(sum(view.solutions), sum(rows), 'profile rows for ' + handle)
      assert.equal(board.find(p => p.handle === handle).points, sum(rows), 'board for ' + handle)
    }
  }
  const solutions = db.filter(r => r.handle === 'ddanila')
  const profile = core.mergeProfile({ handle: 'ddanila', solutions, points: sum(solutions),
    live: [], events: [], claims: 0 }, 'ddanila', w, db, added)
  // A fictitious ledger row also adds a zero-point duplicate to the raw
  // profile. Account for it explicitly. It is not a suitable fix.
  const spurious = r => r.pr_url.endsWith('/pull/' + shadow.pr)
  const shadows = profile.solutions.filter(spurious)
  assert.equal(shadows.length, w === control ? 1 : 0)
  assert.equal(sum(shadows), 0)
  const actual = profile.solutions.filter(r => !spurious(r))
  assert.equal(actual.length, 2)
  assert.equal(profile.points, paid ? 10 : 0)
  for (const [id, pts] of [[leaf, 1], [h3, 9]]) {
    const r = map(actual).get(id)
    assert.equal(r.points, paid ? pts : 0)
    assert.equal(r.held ?? 0, paid ? 0 : pts)
  }
}

test('all 512 combinations of overlapping PR and database results, before and after the control', () => {
  const original = [base, control].map(snapshot)
  for (let mask = 0; mask < 2 ** other.length; mask++) {
    const db = viaSite.concat(other.filter((_, n) => mask & (1 << n)).map(unheld))
    verify(base, db, false)
    verify(control, db, true)
    const result = reviewed(db)
    verify(result, db, true)
    assert.deepEqual(released(result), after)
    assert.deepEqual(merged(result, db), merged(control, db))
  }
  assert.deepEqual([base, control].map(snapshot), original)
})

test('the combined list never closes a second copy of this root', () => {
  for (const db of [viaSite, records.map(unheld)]) {
    const extra = core.extraCredits(base, db)
    for (const allow of [false, true]) {
      const result = closeModule.splitClosings(db, extra, [], base.splits(), () => null, () => null, () => allow)
      assert.deepEqual(result, { closed: [], held: [] })
      const rows = rowModule.withClosings(merged(base, db), result.closed)
      assert.deepEqual(rows, merged(base, db))
      assert.equal(map(rows).get(z).pr_url, rootPR)
      assert.equal(map(rows).get(z).points, 21)
    }
  }
})

test('an incorrect polarity or a different step does not release the older point', () => {
  for (const patch of [{ polarity: 'disproof' }, { id: unused + '.H1', path: proof(unused + '.H1') }]) {
    const changed = compute([...entries, { ...shadow, ...patch }])
    assert.equal(changed.firsts.get(leaf).held, 1)
    assert.deepEqual(released(changed), before)
  }
  for (const pr of [35548, 41431, 66652]) {
    const cut = compute([...entries.filter(e => e.pr !== pr), shadow])
    assert.equal(cut.firsts.get(leaf).held, 1)
    assert.equal(cut.firsts.get(z).pr_url, rootPR)
  }
})

test('only the explicitly reviewed four reductions are released, with all original identities', () => {
  const observedOnce = reviewed(viaSite)
  const identities = w => [...w.firsts].map(([id, c]) => [id, ...first(c), c.first, c.created_at])
  assert.deepEqual(identities(observedOnce), identities(base))
  assert.equal(base.credits.length, observedOnce.credits.length)
  assert.equal(observedOnce.events, base.events)
  assert.equal(observedOnce.firsts.has(h3), false)
  assert.equal(reviewed(viaSite, plan, observedOnce), observedOnce)
  assert.deepEqual(released(observedOnce), after)
  assert.deepEqual(released(base), before)
  const values = w => merged(w, viaSite)
  const old = values(base)
  const updated = values(observedOnce)
  assert.deepEqual(old.map(first), updated.map(first))
  assert.equal(sum(updated) - sum(old), 14) // 10 for ddanila, 1 for AmitPinchasi, 3 for Narden91
  const by = handle => sum(updated.filter(r => r.handle === handle)) - sum(old.filter(r => r.handle === handle))
  assert.deepEqual(['ddanila', 'Narden91', 'AmitPinchasi', 'GusEllerm', 'illya-naumov'].map(by), [10, 3, 1, 0, 0])
  assert.equal(updated.find(r => optional(r.problem_id)).points, 0)
})

test('incomplete or conflicting review and solver evidence leave the entire decision on hold', () => {
  const reject = (p, db = viaSite, w = base, ps = prices) => assert.equal(reviewed(db, p, w, ps), w)
  for (let depth = 0; depth < 4; depth++) {
    function mutate(op) {
      const bad = structuredClone(plan)
      let branch = bad
      for (let k = 0; k < depth; k++) branch = branch.steps[0].closed
      op(branch)
      reject(bad)
    }
    mutate(b => { b.reduction += '.R1' })
    mutate(b => { b.split.handle = 'other' })
    mutate(b => { b.split.pr++ })
    mutate(b => { b.steps.length-- })
    mutate(b => { b.steps[1].pr++ })
    mutate(b => { b.steps.reverse() })
    mutate(b => { b.steps[0] = null })
    mutate(b => { b.steps[0].points++ })
    mutate(b => { b.steps[0].pr = 236848 })
    if (depth < 3) mutate(b => { b.steps[0].closed = null })
  }
  reject(plan, [])
  reject(plan, other.map(unheld))
  reject(plan, [...viaSite, signed])
  reject(plan, records) // after-escrow amounts are not eligible inputs
  for (const row of other) {
    for (const patch of [{ polarity: 'disproof' }, { handle: 'other' }, { points: 999 },
      { agent: row.agent === 'reduction' ? 'codex' : 'reduction' }, { pr_url: rootPR + '#mismatch' }]) {
      reject(plan, viaSite.concat({ ...unheld(row), ...patch }))
    }
  }
  for (const row of other.filter(r => r.agent === 'reduction')) {
    for (const patch of [{ contributors: [] }, { contributors: ['other'] },
      { created_at: '2026-11-30T00:00:00Z' }]) {
      reject(plan, viaSite.concat({ ...unheld(row), ...patch }))
      const firsts = new Map(base.firsts)
      firsts.set(row.problem_id, { ...firsts.get(row.problem_id), ...patch })
      reject(plan, viaSite, { ...base, firsts })
    }
  }
  for (const incomplete of [null, {}, Array(1), [plan, plan], [null, plan]]) {
    assert.equal(reviewedWorld(base, viaSite, prices, incomplete), base)
  }
  for (const p of [30151, 35548, 36183, 41431, 41494, 66642, 66652, 140668, 236847, 404334]) {
    const rest = entries.filter(e => e.pr !== p)
    reject(plan, viaSite, compute(rest))
  }
  for (const f of facts.filter(f => f.reduction !== unused)) {
    const incomplete = new Map(prices)
    incomplete.delete(f.id)
    reject(plan, viaSite, base, incomplete)
    reject(plan, viaSite, { ...base, compensation: [{ problem: f.id }] })
  }
})
