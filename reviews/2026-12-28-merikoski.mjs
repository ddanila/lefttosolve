// Offline comparison for Left to Solve receipts 165306, 84385 and 84439. Run with Node 24.
// Pass a checkout of lefttosolve2/open-math-agents at
// cbb29dcf3843c67993be7ce2707e6661489b23f0 or 0e17185a797177efeb886d467b10082f94b6b707,
// including lib and data. Only lib/steps.ts changed among the eight inputs.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'

const source = process.argv[2]
assert(source && process.argv.length === 3, 'Pass the upstream checkout as the only argument')
const files = {
  'data/utility.json': 'b06e68d1ccf96eb5be69250d3f2254a0f41e007c',
  'data/twins.json': 'ab1a432733b10afe22170d54e94ab285bc512681',
  'lib/ledgercore.ts': '24b1130a0626d9669682135fa2e2f1cc2a4414df',
  'lib/steps.ts': '36d6b5781a2b03cb0d4a3266a237f6e21cdf2e6d',
  'lib/settled.ts': '702046226cf5465eeedbdc993ce9f17ea978e765',
  'lib/points.ts': '89084f5431eb89b86bcc980ee1a0c9af6b8a0db9',
  'lib/corrections.ts': 'b6ceb954191b43bedfda33652ed9583aa0d381e5',
  'lib/taken-core.ts': '12cd1ab2aa8c02a74b88f88b46beefa8fc251db5',
}

// Make the upstream TypeScript imports work without its application bundler.
async function loadScoring() {
  const dir = mkdtempSync(join(tmpdir(), 'merikoski-'))
  try {
    mkdirSync(join(dir, 'lib'))
    mkdirSync(join(dir, 'data'))
    writeFileSync(join(dir, 'package.json'), '{"type":"module"}')
    for (const [file, blob] of Object.entries(files)) {
      const bytes = readFileSync(join(source, file))
      const hash = createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex')
      const updatedSteps = file === 'lib/steps.ts' && hash === '3ac6f21231131d8ac316d968d295494bc4e01ed7'
      if (!updatedSteps) assert.equal(hash, blob, 'Unexpected source revision for ' + file)
      const text = bytes.toString('utf8')
      writeFileSync(join(dir, file), file.endsWith('.ts') ? text
        .replaceAll(/from "@\/lib\/([a-z-]+)"/g, 'from "./$1.ts"')
        .replace('from "@/data/utility.json"', 'from "../data/utility.json" with { type: "json" }')
        : text)
    }
    return await Promise.all(['ledgercore', 'steps'].map(name =>
      import(pathToFileURL(join(dir, 'lib', name + '.ts')).href)))
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

const [{ computeWorld, extraCredits, mergeSolved }, { ledgerStepIndex }] = await loadScoring()
const root = 'Erdos5.erdos_5.variants.merikoski_bounded_gaps'
const reduction = root + '.R1'
const h1 = reduction + '.H1'
const h2 = reduction + '.H2'
const lookup = id => id === root
  ? { id, kind: 'known', difficulty: 31, fame: 55, prize: null, forumPosts: 3 }
  : undefined
const steps = ledgerStepIndex([h1, h2].map((id, i) =>
  ({ id, parent: root, reduction, k: i + 1, points: 8 })))

// Public /api/ledger entries for PRs 4415 and 4443.
const split = {
  pr: 4415, path: 'reductions/' + reduction + '.lean', kind: 'reduction', id: reduction,
  handle: 'marcusbuffett', agent: 'codex', model: 'gpt-6.2-astra',
  merged_at: '2026-11-27T08:41:43.000Z', polarity: 'proof', hyps: 2,
}
const older = {
  pr: 4443, path: 'proofs/' + h2 + '.lean', kind: 'proof', id: h2,
  handle: 'ivillar', agent: 'claude-code', model: 'claude-opus-5-5',
  merged_at: '2026-11-27T08:49:02.000Z', polarity: 'proof', hyps: null,
}
// Model the site's H1 solution at the registered step price, before escrow.
const receipt = {
  problem_id: h1, handle: 'ddanila', agent: 'codex', model: 'gpt-6', polarity: 'proof',
  pr_url: 'https://lefttosolve.com/r/165306#proofs/' + h1 + '.lean',
  contributors: null, points: 8, created_at: '2026-12-28T10:30:24.96181+00:00',
}

function replay(entries, rows) {
  const world = computeWorld(entries, lookup, steps, 'lefttosolve2/open-math-agents')
  const results = mergeSolved(rows, extraCredits(world, rows), world)
  const points = id => results.find(row => row.problem_id === id)?.points ?? null
  assert.equal(new Set(results.map(row => row.problem_id)).size, results.length)
  return { held: world.held(receipt), H1: points(h1), H2: points(h2), root: points(root) }
}

const mixed = replay([split, older], [receipt])
assert.deepEqual(mixed, { held: true, H1: 0, H2: 8, root: null })
// Synthetic control only. No PR actually corresponds to the H1 receipt.
const controlEntry = {
  ...older, pr: 999999999, id: h1, path: 'proofs/' + h1 + '.lean', handle: receipt.handle,
  agent: receipt.agent, model: receipt.model, merged_at: receipt.created_at,
}
const control = replay([split, older, controlEntry], [receipt])
assert.deepEqual(control, { held: false, H1: 8, H2: 8, root: 1 })
assert.deepEqual(replay([split, controlEntry], [receipt]), { held: true, H1: 0, H2: null, root: null })
console.table({ mixed, control })

// On December 29 a direct proof of the Merikoski parent landed too.
// Check its recorded 15 points independently of the original mixed tree.
const direct = {
  pr: 398472, path: 'proofs/' + root + '.lean', kind: 'proof', id: root,
  handle: 'poyih', agent: null, model: null, merged_at: '2026-12-29T00:58:53.000Z',
  polarity: 'proof', hyps: null,
}
const directResult = replay([split, older, direct], [receipt])
assert.deepEqual(directResult, { held: true, H1: 0, H2: 8, root: 15 })
// Keep the direct proof first in the control. This models recognition after the root landed.
const laterControl = { ...controlEntry, merged_at: '2026-12-29T01:00:00.000Z' }
const laterResult = replay([split, older, direct, laterControl], [receipt])
assert.deepEqual(laterResult, { held: false, H1: 8, H2: 8, root: 15 })
console.table({ directResult, laterResult })

// The root landed first. The reduction and H2 are also public PR ledger entries.
// The registered step price is 15. Both receipts below are modeled before escrow.
const ids = [1, 2, 3].map(k => 'mo-365240.R1.H' + k)
const moRoot = 'mo-365240'
const moSteps = ledgerStepIndex(ids.map((id, i) =>
  ({ id, parent: moRoot, reduction: moRoot + '.R1', k: i + 1, points: 15 })))
const moLookup = id => id === moRoot
  ? { id, kind: 'open', difficulty: 55, fame: 33, prize: null, forumPosts: 1 }
  : undefined
const moEntries = [
  { pr: 255345, id: moRoot, handle: 'kent234535', merged_at: '2026-12-11T20:45:09.000Z',
    kind: 'proof', hyps: null, agent: 'Codex', model: 'gpt-6.2-sol' },
  { pr: 256781, id: moRoot + '.R1', handle: 'bigdegenenergy', merged_at: '2026-12-11T23:38:33.000Z',
    kind: 'reduction', hyps: 3, agent: null, model: null },
  { pr: 262816, id: ids[1], handle: 'poyih', merged_at: '2026-12-12T13:29:45.000Z',
    kind: 'proof', hyps: null, agent: null, model: null },
].map(e => ({ ...e, path: e.kind + 's/' + e.id + '.lean', polarity: 'proof' }))
const moRows = [
  { id: ids[0], receipt: 84385, time: '2026-12-19T06:53:48.24894+00:00' },
  { id: ids[2], receipt: 84439, time: '2026-12-19T06:13:34.592002+00:00' },
].map(({ id, receipt, time }) => ({
  problem_id: id, handle: 'ddanila', agent: 'codex', model: 'gpt-6', polarity: 'proof',
  pr_url: 'https://lefttosolve.com/r/' + receipt + '#proofs/' + id + '.lean',
  points: 15, created_at: time, contributors: null,
}))
// These synthetic entries never leave the local replay. They model both receipt
// proofs being visible when the ledger decides whether the tree is complete.
const moControl = moRows.map((row, i) => ({
  ...moEntries[2], id: row.problem_id, handle: row.handle, pr: 999999990 + i,
  agent: row.agent, model: row.model, path: 'proofs/' + row.problem_id + '.lean',
  merged_at: row.created_at,
}))
function replayMO(entries) {
  const world = computeWorld(entries, moLookup, moSteps, 'lefttosolve2/open-math-agents')
  const results = mergeSolved(moRows, extraCredits(world, moRows), world)
  assert.equal(new Set(results.map(row => row.problem_id)).size, results.length)
  const solution = id => results.find(row => row.problem_id === id)
  assert.equal(solution(moRoot).handle, 'kent234535')
  assert.equal(solution(ids[1]).handle, 'poyih')
  const [H1, H2, H3] = ids.map(id => solution(id).points)
  return { H1, H2, H3, root: solution(moRoot).points }
}

const mixedMO = replayMO(moEntries)
const controlMO = replayMO([...moEntries, ...moControl])
assert.deepEqual(mixedMO, { H1: 0, H2: 0, H3: 0, root: 47 })
assert.deepEqual(controlMO, { H1: 15, H2: 15, H3: 15, root: 47 })
for (const entry of moControl) assert.deepEqual(replayMO([...moEntries, entry]), mixedMO)
// After the December 22 change a reduction merged after a direct solution
// remains unpaid. This tests that date rule without changing the historical case.
const after = [...moEntries, ...moControl].map((e, i) => ({
  ...e, merged_at: '2026-12-' + (22 + i) + 'T20:00:00.000Z',
}))
assert.deepEqual(replayMO(after), mixedMO)
console.table({ mixedMO, controlMO })
