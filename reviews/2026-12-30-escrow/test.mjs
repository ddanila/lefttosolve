// Run with Node 24 and the upstream checkout as the sole argument.
// The earlier comparison also runs, including all its checks of upstream Git blob IDs.
import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { reviewedWorld } from './reviewed.ts'
import { core, root, reduction, h1, h2, lookup, steps, split, older, receipt,
  direct, ids, moRoot, moSteps, moLookup, moEntries, moRows } from '../2026-12-28-merikoski.mjs'

assert.equal(typeof core.heldFromTable, 'function')
const repo = 'lefttosolve2/open-math-agents'
// Hypothetical decisions for these tests only. There is no live approval.
const merikoski = {
  reduction, split: { pr: 4415, handle: 'marcusbuffett' },
  direct: { pr: 398472, handle: 'poyih' },
  steps: [{ receipt: 165306, handle: 'ddanila', points: 8 }, { pr: 4443, handle: 'ivillar', points: 8 }],
}
const mo = {
  reduction: moRoot + '.R1', split: { pr: 256781, handle: 'bigdegenenergy' },
  direct: { pr: 255345, handle: 'kent234535' },
  steps: [
    { receipt: 84385, handle: 'ddanila', points: 15 },
    { pr: 262816, handle: 'poyih', points: 15 },
    { receipt: 84439, handle: 'ddanila', points: 15 },
  ],
}
const decisions = [merikoski, mo]
const prices = new Map([...steps, ...moSteps])
const records = [receipt, ...moRows]
const entries = [split, older, direct, ...moEntries]
const known = id => lookup(id) ?? moLookup(id)
const compute = (es = entries, ps = prices) => core.computeWorld(es, known, ps, repo)
const base = compute()
const idsOfInterest = [root, h1, h2, moRoot, ...ids]
const before = [15, 0, 8, 47, 0, 0, 0]
const after = [15, 8, 8, 47, 15, 15, 15]

const values = (world, rows = records) => {
  const extra = core.extraCredits(world, rows)
  const shown = core.mergeSolved(rows, extra, world)
  assert.equal(shown.length, 7)
  const byId = new Map(shown.map(r => [r.problem_id, r]))
  return idsOfInterest.map(id => byId.get(id).points)
}

const firsts = w => [...w.firsts].map(([id, c]) => [id, c.pr_url, c.handle, c.first, c.created_at])

function checkViews(world, rows, amounts) {
  const extra = core.extraCredits(world, rows)
  const expected = new Map([['poyih', amounts[0] + amounts[5]], ['kent234535', amounts[3]],
    ['ivillar', amounts[2]], ['ddanila', amounts[1] + amounts[4] + amounts[6]]])
  const people = [...expected.keys()]
  const sum = xs => xs.reduce((a, x) => a + x.points, 0)
  const db = people.map(handle => {
    const solutions = rows.filter(r => r.handle === handle)
    return { handle, solutions, points: sum(solutions), live: [], events: [], claims: 0 }
  }).filter(p => p.solutions.length)
  const boardRows = db.map(p => ({
    handle: p.handle, points: p.points, solved: p.solutions.length, disproofs: 0, claims: 0,
    handed_back: 0, last_seen: null, agent: null, model: null,
  }))
  const board = core.mergeBoard(boardRows, undefined, rows, undefined, extra, world)
  assert.deepEqual(values(world, rows), amounts)
  assert.equal(board.length, expected.size)
  for (const [handle, amount] of expected) {
    const profile = core.mergeProfile(db.find(p => p.handle === handle) ?? null, handle, world, rows, extra)
    assert.equal(profile.points, amount, 'profile for ' + handle)
    assert.equal(sum(profile.solutions), amount)
    assert.equal(board.find(p => p.handle === handle).points, amount, 'board for ' + handle)
  }
  const compact = core.heldFromTable(JSON.parse(JSON.stringify(world.escrowTable())))
  for (const r of [...rows, ...world.credits]) assert.equal(compact(r), world.held(r))
  return board
}

test('two reviewed branches, both direct winners and all five step solver identities retained', () => {
  const seen = structuredClone([base.credits, base.byHandle, base.firsts, base.escrowTable(), records])
  checkViews(base, records, before)
  const w = reviewedWorld(base, records, prices, decisions)
  checkViews(w, records, after)
  assert.deepEqual(firsts(w), firsts(base))
  assert.equal(w.credits.length, base.credits.length)
  assert.equal(w.events, base.events)
  for (const id of [root, moRoot, h2]) assert.equal(w.firsts.get(id), base.firsts.get(id))
  assert.equal(w.firsts.get(ids[1]).held, undefined)
  assert.equal(w.firsts.get(ids[1]), w.byHandle.get('poyih').find(c => c.problem_id === ids[1]))
  assert.deepEqual([base.credits, base.byHandle, base.firsts, base.escrowTable(), records], seen)
  assert.equal(reviewedWorld(w, records, prices, decisions), w)
  assert.deepEqual(values(base), before)
})

test('matching database mirrors for direct or step PRs never pay twice', () => {
  const mirrors = [...base.firsts.values()].map(({ held, first, ...r }) => ({ ...r, points: held ?? r.points }))
  for (let mask = 0; mask < 2 ** mirrors.length; mask++) {
    const rows = [...records, ...mirrors.filter((_, n) => mask & (1 << n))]
    checkViews(base, rows, before)
    checkViews(reviewedWorld(base, rows, prices, decisions), rows, after)
  }
})

test('same ledger with three receipts arriving or disappearing in any combination', () => {
  for (let mask = 0; mask < 8; mask++) {
    const rows = records.filter((_, k) => mask & (1 << k))
    const result = reviewedWorld(base, rows, prices, decisions)
    assert.equal(result.held(receipt), !(mask & 1))
    assert.equal(result.held(moRows[1]), (mask & 6) !== 6)
    assert.equal(result.firsts.get(ids[1]).points, (mask & 6) === 6 ? 15 : 0)
  }
  assert.equal(reviewedWorld(base, records, prices), base)
  assert.equal(reviewedWorld(base, records, prices, [...decisions, ...decisions]), base)
  assert.deepEqual(values(reviewedWorld(base, records, prices, [mo])), [15, 0, 8, 47, 15, 15, 15])
  assert.deepEqual(values(reviewedWorld(base, records, prices, [merikoski])), [15, 8, 8, 47, 0, 0, 0])
})

function refuse(w = base, rows = records, ps = prices, check = mo) {
  assert.equal(reviewedWorld(w, rows, ps, [check]), w)
}
test('incomplete or conflicting first-solve evidence stays held', () => {
  for (const missing of moEntries) refuse(compute(entries.filter(e => e !== missing)))
  for (const r of moRows) {
    refuse(base, [...records, r])
    refuse(base, [...records, { ...r, problem_id: 'Other' }])
    for (const patch of [
      { polarity: 'disproof' }, { polarity: 'pending' }, { agent: 'reduction' }, { handle: 'other' },
      { points: 0 }, { points: 1 }, { points: 16 }, { problem_id: 'Other' }, { pr_url: r.pr_url + '#closed' },
      { pr_url: r.pr_url.replace('lefttosolve.com', 'example.com') },
      { created_at: 'unknown' }, { created_at: '2026-12-01T00:00:00Z' },
    ]) refuse(base, records.map(s => s === r ? { ...s, ...patch } : s))
  }
  for (const id of [moRoot, ids[1]]) {
    const row = base.firsts.get(id)
    for (const patch of [{ polarity: 'disproof' }, { handle: 'other' }, { pr_url: 'other' }])
      refuse(base, [...records, { ...row, points: row.held ?? row.points, ...patch }])
    for (const patch of [{ polarity: 'disproof' }, { handle: 'other' }, { pr: 999999999 }])
      refuse(compute(entries.map(e => e.id === id ? { ...e, ...patch } : e)))
  }
  const other = { ...moEntries[2], id: ids[0], pr: 999999999, path: 'proofs/' + ids[0] + '.lean' }
  refuse(compute([...entries, other]))
  refuse(compute(entries.filter(e => e !== direct)), records, prices, merikoski)
})

test('registration, ordered steps, PR numbers, solver names and prices are all bound', () => {
  for (const id of ids) {
    const p = new Map(prices)
    p.delete(id)
    refuse(base, records, p)
    p.set(id, { reduction, points: 15 })
    refuse(base, records, p)
    p.set(id, { reduction: mo.reduction, points: 14 })
    refuse(base, records, p)
  }
  refuse(base, records, new Map([...prices, [mo.reduction + '.H4', prices.get(ids[0])]]))
  for (const key of ['split', 'direct']) {
    for (const patch of [{ pr: 1 }, { handle: 'other' }])
      refuse(base, records, prices, { ...mo, [key]: { ...mo[key], ...patch } })
  }
  for (const steps of [mo.steps.slice(1), [...mo.steps].reverse(), [...mo.steps, mo.steps[1]]])
    refuse(base, records, prices, { ...mo, steps })
  for (const step of mo.steps) {
    for (const patch of [{ pr: 1 }, { receipt: 1 }, { handle: 'other' }, { points: 0 }])
      refuse(base, records, prices, { ...mo, steps: mo.steps.map(s => s === step ? { ...s, ...patch } : s) })
  }
})

test('settled parent, special compensation or nested target requires a separate decision', () => {
  const day = n => '2026-12-' + n + 'T20:00:00.000Z'
  const es = moEntries.map((e, k) => ({ ...e, merged_at: day(22 + k) }))
  const w = compute(es)
  assert.equal([...w.splits()][0].settled, true)
  refuse(w, moRows.map(r => ({ ...r, created_at: day(26) })))
  refuse({ ...base, compensation: [{ problem: ids[1] }] })
  refuse(base, records, new Map([...prices, [moRoot, { reduction: 'enclosing.R1', points: 47 }]]))
  const v = reviewedWorld(base, records, prices, decisions)
  for (const handle of [mo.split.handle, 'other']) {
    const disproof = { ...moRows[0], handle, polarity: 'disproof' }
    assert.equal(v.held(disproof), handle === mo.split.handle)
    assert.equal(core.heldFromTable(v.escrowTable())(disproof), base.held(disproof))
  }
})

test('three credited receipts agree with the archived holds and landing records', () => {
  function read(name) {
    const file = new URL('../2026-12-29-' + name + '.tsv', import.meta.url)
    const [labels, ...data] = readFileSync(file, 'utf8').trimEnd().split('\n').map(l => l.split('\t'))
    return data.map(r => Object.fromEntries(labels.map((label, k) => [label, r[k]])))
  }
  const holds = read('holds')
  const landed = read('receipts')
  for (const row of records) {
    const item = holds.filter(h => h.step_id === row.problem_id)
    assert.equal(item.length, 1)
    const [h] = item
    assert.deepEqual([h.profile_utc, +h.held_points, h.entry_url, h.missing_public_steps],
      [row.created_at, row.points, row.pr_url.split('#')[0], '-'])
    const [r] = landed.filter(r => r.target === h.step_id && h.entry_url.endsWith('/r/' + r.receipt))
    assert.deepEqual([r.state, r.record, r.source, r.path],
      ['landed', 'exact', 'r/' + r.receipt, 'proofs/' + row.problem_id + '.lean'])
    assert(Date.parse(r.landed_at) <= Date.parse(h.profile_utc))
  }
  const other = landed.find(r => r.receipt === '84438')
  assert.deepEqual([other.state, other.record, other.source, other.target],
    ['landed', 'other', 'pull/262816', ids[1]])
  refuse(base, [...records, { ...moRows[0], problem_id: ids[1],
    pr_url: 'https://lefttosolve.com/r/84438#proofs/' + ids[1] + '.lean' }])
})

test('incomplete manifest and ambiguous sources do not trigger a release', () => {
  for (const check of [null, {}, { ...mo, steps: null }, { ...mo, direct: null },
    { ...mo, steps: [mo.steps[0], , mo.steps[2]] }, { ...mo, steps: ['1', '2', '3'] }]) {
    refuse(base, records, prices, check)
  }
  refuse(base, [...records, { ...receipt, pr_url: null }])
  refuse(base, [...records, { ...receipt, pr_url: base.firsts.get(ids[1]).pr_url + '#closed' }])
})

test('a nested branch and an unrelated incomplete reduction keep their own holds', () => {
  const sub = h1 + '.R2'
  const other = moRoot + '.R2'
  const red = (id, pr) => ({ ...split, id, path: 'reductions/' + id + '.lean', pr,
    merged_at: '2026-12-17T00:00:00Z' })
  const prove = (id, pr) => ({ ...older, id, path: 'proofs/' + id + '.lean', pr,
    merged_at: '2026-12-18T00:00:00Z' })
  const es = [...entries, red(sub, 900000001), prove(sub + '.H1', 900000002),
    red(other, 900000003), prove(other + '.H1', 900000004)]
  const ps = new Map(prices)
  for (const rid of [sub, other]) for (const n of [1, 2]) {
    ps.set(rid + '.H' + n, { reduction: rid, points: 4 })
  }
  const original = compute(es, ps)
  const updated = reviewedWorld(original, records, ps, decisions)
  for (const rid of [sub, other]) {
    const c = original.firsts.get(rid + '.H1')
    assert.equal(c.held, 4)
    assert.equal(updated.firsts.get(c.problem_id), c)
    assert.equal(updated.held(c), true)
    assert.equal(core.heldFromTable(updated.escrowTable())(c), true)
  }
  assert.equal(updated.held(receipt), false)
  assert.equal(updated.held(moRows[0]), false)
})
