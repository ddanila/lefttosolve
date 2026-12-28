// Offline comparison for Left to Solve receipt 165306. Run with Node 24.
// Pass a checkout of lefttosolve2/open-math-agents at
// cbb29dcf3843c67993be7ce2707e6661489b23f0, including lib and data.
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
      assert.equal(hash, blob, 'Unexpected source revision for ' + file)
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
