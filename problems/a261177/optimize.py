"""Generate candidate orbit prices. Only bounds.py is needed to verify them."""
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from bounds import Board, norm

SCALE = 10000


def optimize(board):
    count = len(board.cells)
    objective = [board.counts[x] for x in board.cells]+[1]*len(board.trees)
    # Bound the trial prices to keep the first LP bounded even with few cuts.
    cap = max(map(norm, board.cells))*max(board.weights.values())
    limits = [(0, cap)]*count + [(None, None)]*len(board.trees)
    price = [0]*count
    cuts = {}
    for _ in range(500):
        changed = False
        for j, (value, positions) in enumerate(board.maxima(price, SCALE)):
            key = (j, tuple(sorted(positions)))
            score = value+sum(price[x] for x in positions)
            if key not in cuts or cuts[key] < score:
                cuts[key] = score
                changed = True
        if not changed:
            break
        rows, cols = [], []
        for i, (j, positions) in enumerate(cuts):
            for k in (*positions, count+j):
                rows.append(i)
                cols.append(k)
        mat = coo_matrix((-np.ones(len(rows)), (rows, cols)), shape=(len(cuts),len(objective)))
        result = linprog(objective, A_ub=mat, b_ub=-np.array(list(cuts.values()))/SCALE,
                         bounds=limits, method='highs')
        if not result.success:
            raise RuntimeError(result.message)
        p = result.x[:count]
        price = np.rint((p-p.min())*SCALE).astype(int).tolist()
    return price


if __name__ == '__main__':
    data = {'scale': SCALE}
    for n in range(2, 14):
        board = Board(n)
        data[n] = optimize(board)
        print(n, board.radial(), board.upper(data[n], SCALE), flush=True)
    Path(__file__).with_name('prices.json').write_text(json.dumps(data, indent=2)+'\n')
