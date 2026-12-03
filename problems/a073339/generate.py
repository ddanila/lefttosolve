"""Generate the shared checkpoint proof for OEIS A073339 R1.H1."""
from collections import defaultdict
from pathlib import Path

STARTS = 500
CHUNK = 10_000
STOP_LIMIT = 689_027


def checkpoints():
    """Record an edge at each merge, terminal state, or chunk boundary."""
    active = {x: (1, x) for x in range(1, STARTS + 1)}
    edges = {}
    terminals = set()
    for k in range(1, STOP_LIMIT):
        if not active:
            return edges, terminals
        arrivals = defaultdict(list)
        for x, origin in active.items():
            arrivals[abs(x - k // x)].append(origin)
        active = {}
        for x, origins in arrivals.items():
            node = (k + 1, x)
            if x == 0:
                terminals.add(node)
            if x == 0 or len(origins) > 1 or node[0] - origins[0][0] >= CHUNK:
                for origin in origins:
                    edges[origin] = node
                if x:
                    active[x] = node
            else:
                active[x] = origins[0]
    if active:
        raise ValueError(f"{len(active)} trajectories did not terminate by {STOP_LIMIT}")
    return edges, terminals


def name(node):
    k, x = node
    return f"t{k}_{x}"


def main():
    edges, terminals = checkpoints()
    print(Path(__file__).with_name("certificate-prefix.lean.in").read_text())
    for k, x in sorted(edges.keys() | terminals, reverse=True):
        node = (k, x)
        if node in terminals:
            print(f"private theorem {name(node)} : Ends {k} 0 := halt {k}")
        else:
            end, next_x = edges[node]
            print(f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem {name(node)} : Ends {k} {x} :=
  back {k} {x} {end-k} {next_x} (by decide) {name((end, next_x))}""")

    for block in range(20):
        lo = 1 + 25 * block
        hi = lo + 24
        print(f"""
private theorem block{block} (n : ℕ) (hl : {lo} ≤ n) (hu : n ≤ {hi}) :
    Ends 1 n := by
  interval_cases n""")
        for x in range(lo, hi + 1):
            print(f"  · exact {name((1, x))}")

    print("""
private theorem starts (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 500) : Ends 1 n := by
  let g := (n - 1) / 25
  have hg : g < 20 := by dsimp [g]; omega
  have hl : 25 * g + 1 ≤ n := by dsimp [g]; omega
  have hu : n ≤ 25 * g + 25 := by dsimp [g]; omega
  clear_value g
  interval_cases g""")
    for block in range(20):
        print(f"  · exact block{block} n (by omega) (by omega)")
    print("""
theorem OMA.solution : OMA.R_oeis_a073339_R1.H1 := by
  intro n hn hm
  obtain ⟨len, h⟩ := starts n hn hm
  have hv := run_abs n 1 len (by decide)
  change run len 1 n = (b n (1 + len)).natAbs at hv
  rw [h] at hv
  exact ⟨1 + len, by omega, Int.natAbs_eq_zero.mp hv.symm⟩""")


if __name__ == "__main__":
    main()
