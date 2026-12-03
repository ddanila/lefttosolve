"""Reproduce the first A381616 child for the term-2,000 cutoff."""

import argparse
import runpy
from pathlib import Path


def generate_first_segment(source):
    tools = runpy.run_path(str(source / 'generate_checkpoints.py'))
    target, depth, chunk = 2000, 16, 50
    history, _, _, action = tools['snapshot_at'](depth, target, target)
    count = (action + chunk - 1) // chunk
    scheduler = (source / 'scheduler.lean.in').read_text()
    yield scheduler.replace('import OMAStatements.S_oeis_a381616',
                            'import OMAReductions.R_oeis_a381616_R1_H1_R1', 1)
    yield from tools['generate_computed'](depth, target, chunk, count, lanes=True)
    yield from tools['generate_prefix_check'](depth, target, target, 1024)
    yield f"""
def replayBoundary := checkpointState{count}
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem replayBoundaryIndex : replayBoundary.1 = {target} := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem replayBoundaryHistory : replayBoundary.2.history = proposedTerms0.reverse := by
  decide +kernel
theorem replayBoundaryCorrect : replayBoundary.2.history = build {target} :=
  replayBoundaryIndex ▸ sound{count}.1
theorem firstSegmentProfile : PrefixProfile (fun i => packedTable.lookup i) {target} := by
  rw [marksEq]
  exact prefixTrace.profile (replayBoundaryCorrect.symm.trans replayBoundaryHistory)
"""
    witnesses = tools['witness_rows']()
    for length, start, _ in witnesses:
        end = start + length
        if end > target:
            continue
        window = ', '.join(map(str, reversed(history[max(0, end - length - 2):end])))
        yield f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun{length} : IsRunStart {length} {start} := by
  apply sliceRun_sound (window := [{window}]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel
"""
    yield """
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a381616_R1_H1_R1.H1 := by
  refine ⟨firstSegmentProfile, ?_⟩
  intro n hn hmax
  interval_cases n
"""
    for length, start, _ in witnesses:
        if start + length <= target:
            yield f'  · intros; exact ⟨{start}, by decide, firstSegmentRun{length}⟩\n'
        else:
            yield '  · intros; contradiction\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--source', type=Path, default=Path(__file__).parent,
                        help='directory containing the generator and scheduler template')
    args = parser.parse_args()
    proof = ''.join(generate_first_segment(args.source))
    args.output.write_text(proof.replace('set_option maxRecDepth 10000 in',
                                         'set_option maxRecDepth 100000 in'))
