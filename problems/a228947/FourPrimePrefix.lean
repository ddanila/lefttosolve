import Replay
open A228947
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem fourPrimeFirstChunk : replayPrefix replayLeaf replayGap (orderedTighten isPrimeSlot) [.tighten 1 5, .tighten 2 7, .tighten 3 11, .split 0 5, .split 1 7, .close, .tighten 2 11, .tighten 3 13, .split 1 11, .close, .tighten 2 13, .tighten 3 17, .split 1 13, .split 2 17, .close, .tighten 3 19] [initialBox 4] = some [![.fixed 3, .fixed 11, .lower 17, .lower 19, .lower 1, .lower 1, .lower 1, .lower 1], ![.fixed 3, .lower 13, .lower 13, .lower 17, .lower 1, .lower 1, .lower 1, .lower 1], ![.lower 5, .lower 5, .lower 7, .lower 11, .lower 1, .lower 1, .lower 1, .lower 1]] := by decide +kernel
