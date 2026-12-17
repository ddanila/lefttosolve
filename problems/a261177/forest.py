"""Print the Lean component data from the search's literal schedules."""
import ast
from pathlib import Path

from bounds import Board


def schedule(n):
    source = Path(__file__).with_name("seats.py").read_text()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.If) and ast.unparse(node.test) == f"n == {n}":
            roots, finish = (ast.literal_eval(stmt.value) for stmt in node.body[:2])
            return roots, finish
    raise ValueError(n)


def flatten(tree, size):
    label, children = tree
    labels, charges = [label], []
    for d, group in children:
        charges.append(d)
        if size // d >= 4:
            charges.append(2 * d)
        for child in group.values():
            xs, ds = flatten(child, size)
            labels.extend(xs)
            charges.extend(ds)
    return labels, charges


def emit(n):
    roots, finish = schedule(n)
    trees = {t[0]: t for t in Board(n).trees}
    print(f"def side{n} : Forest := ⟨[")
    blocks = []
    for i in roots:
        xs, ds = flatten(trees.pop(i), n * n)
        blocks.append(f"  ⟨{xs}, {ds}, {[finish[i]] if i in finish else []}⟩")
    assert all(not children for _, children in trees.values())
    print(",\n".join(blocks) + f"], {list(trees)}⟩\n")


if __name__ == "__main__":
    for side in (7, 8):
        emit(side)
