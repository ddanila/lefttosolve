"""Re-encode the orbit and recurrence certificates as Lean integer tables."""
import argparse
from itertools import permutations
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('certificate', type=Path)
parser.add_argument('--order', type=int, choices=range(8), default=7,
                    help='highest order to emit (default 7, includes the final theorem)')
args = parser.parse_args()
lines = iter(args.certificate.read_text().splitlines())
levels = []
for k in range(8):
    n, nr, ne, nd = map(int, next(lines).split())
    reps = list(map(int, next(lines).split()))
    refs = list(map(int, next(lines).split()))
    vals = list(map(int, next(lines).split()))
    rows = [list(map(int, next(lines).split())) for _ in range(nr-1)]
    assert n == k and len(reps) == len(vals) == nr and len(refs) == ne
    levels.append((n, reps, refs, vals, rows, nd))
assert next(lines, None) is None
ps = [list(permutations(range(n))) for n in range(8)]

def pack(images):
    return sum(v << (3*i) for i,v in enumerate(images))

def unpack(n, code):
    j, r = divmod(code, 8192)
    return j, ps[n][r]

def array(name, ty, entries):
    if len(entries) > 1024:
        print('set_option maxRecDepth 4096 in')
    print(f'private def {name} : Array (Array {ty}) := #[')
    groups = [', '.join(map(str, entries[i:i+32])) for i in range(0, len(entries), 32)]
    print(',\n'.join('  #['+group+']' for group in groups))
    print(']\n')

def large_array(name, ty, entries):
    names = []
    for i in range(0, len(entries), 512):
        page = f"{name}Page{i // 512}"
        array(page, ty, entries[i:i+512])
        names.append(page)
    print(f'private def {name} : Array (Array (Array {ty})) := #[{", ".join(names)}]\n')

limit = args.order
print('namespace MO339464\nopen OMA.S_mo_339464\n')
print('''private def mask0 : Fin 1 → ℕ := fun _ => 0
private def value0 : Fin 1 → ℤ := fun _ => 0

private theorem cover0 (G : SimpleGraph (Fin 0)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 0 (mask0 i))) :=
  ⟨0, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {i} => Fin.elim0 i }⟩⟩

private theorem coeff0 (i : Fin 1) :
    (chromaticPolynomial (decodeEdges 0 (mask0 i))).coeff 1 = value0 i := by
  have he : decodeEdges 0 0 = possibleEdges 0 := by decide +kernel
  change (chromaticPolynomial (decodeEdges 0 0)).coeff 1 = 0
  rw [he, coefficient_complete]
  rfl

private theorem check_chunked {b : ℕ} [NeZero b] (p : Fin b → Prop)
    (h : ∀ i : Fin ((b + 7) / 8), ∀ j : Fin 8, p (certificateIndex b (8 * i.val + j.val))) :
    ∀ x, p x := by
  intro x
  have hi : x.val / 8 < (b + 7) / 8 := by omega
  have hj : x.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : certificateIndex b (8 * (x.val / 8) + x.val % 8) = x := by
    apply Fin.ext
    have hx := x.isLt
    change (8 * (x.val / 8) + x.val % 8) % b = x.val
    rw [Nat.add_comm, Nat.mod_add_div, Nat.mod_eq_of_lt hx]
  exact he ▸ h ⟨_, hi⟩ ⟨_, hj⟩
''')
for n, reps, refs, vals, rows, nd in levels[1:limit+1]:
    b=len(reps)
    a=len(levels[n-1][1])
    refs=[j*(1<<21)+pack(perm) for j,perm in (unpack(n,x) for x in refs)]
    array(f'masks{n}', 'ℕ', reps)
    array(f'values{n}', 'ℤ', vals)
    extension_at = 'arrayAt'
    if len(refs) > 1024:
        large_array(f'extensions{n}', 'ℕ', refs)
        extension_at = 'arrayAtLarge'
    else:
        array(f'extensions{n}', 'ℕ', refs)
    print(f'''private def mask{n} (i : Fin {b}) : ℕ := arrayAt masks{n} i.val
private def value{n} (i : Fin {b}) : ℤ := arrayAt values{n} i.val
private def extensionCode{n} (i : Fin {a}) (s : Fin {1<<(n-1)}) : ℕ :=
  {extension_at} extensions{n} (i.val * {1<<(n-1)} + s.val)
private def extensionTarget{n} (i : Fin {a}) (s : Fin {1<<(n-1)}) : Fin {b} :=
  certificateIndex {b} (extensionCode{n} i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension{n} (i : Fin {a}) : ∀ s : Fin {1<<(n-1)},
    ExtensionCheck {n-1} (mask{n-1} i) s.val (mask{n} (extensionTarget{n} i s))
      (extensionCode{n} i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover{n} (G : SimpleGraph (Fin {n})) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges {n} (mask{n} i))) :=
  cover_next mask{n-1} mask{n} cover{n-1}
    (fun i s => ⟨extensionTarget{n} i s, extension_of_certificate (checkedExtension{n} i s)⟩) G
''')
    if n==1:
        print('''private theorem coeff1 (i : Fin 1) :
    (chromaticPolynomial (decodeEdges 1 (mask1 i))).coeff 1 = value1 i := by
  fin_cases i
  have he : decodeEdges 1 (mask1 0) = possibleEdges 1 := by decide +kernel
  change (chromaticPolynomial (decodeEdges 1 (mask1 0))).coeff 1 = value1 0
  rw [he, coefficient_complete]
  rfl
''')
    else:
        entries=[]
        it=iter(rows)
        for mask in reps:
            if mask == (1<<(n*(n-1)//2))-1:
                entries.append('⟨0,0,0,0,0,0,0⟩')
                continue
            u,v,added,contracted=next(it)
            j,p=unpack(n,added)
            k,q=unpack(n-1,contracted)
            inv = [q.index(i) for i in range(n-1)]
            contractedMap = [inv[u if i==v else i-(i>v)] for i in range(n)]
            section = [contractedMap.index(i) for i in range(n-1)]
            entries.append(f'⟨{u},{v},{j},{k},{pack(p)},{pack(contractedMap)},{pack(section)}⟩')
        assert next(it,None) is None
        array(f'rows{n}', 'CertificateRow', entries)
        print(f'''private def row{n} (i : Fin {b}) : CertificateRow := arrayAt rows{n} i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows{n} (block : Fin {(b+7)//8}) : ∀ j : Fin 8,
    let i := certificateIndex {b} (8 * block.val + j.val)
    certificateCheck (n := {n-1}) mask{n-1} mask{n} value{n-1} value{n} (row{n} i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff{n} (i : Fin {b}) :
    (chromaticPolynomial (decodeEdges {n} (mask{n} i))).coeff 1 = value{n} i :=
  verify_checked_level mask{n-1} mask{n} value{n-1} value{n} row{n} coeff{n-1}
    (check_chunked _ checkedRows{n}) i
''')
for n, reps, refs, vals, rows, nd in levels[:limit+1]:
    print(f'''set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count{n} : classCount {n} = {nd} := by
  rw [classCount_eq_table mask{n} value{n} cover{n} coeff{n}]
  decide +kernel
''')
if limit==7:
    print('''theorem counts : (List.range 8).map classCount = [1, 1, 2, 3, 6, 13, 38, 122] := by
  change [classCount 0, classCount 1, classCount 2, classCount 3, classCount 4,
    classCount 5, classCount 6, classCount 7] = _
  rw [count0, count1, count2, count3, count4, count5, count6, count7]
''')
print('end MO339464')
if limit==7:
    print('theorem OMA.solution : type_of% @OMA.S_mo_339464.main := ⟨MO339464.eval_eq_colorings, MO339464.counts⟩')
