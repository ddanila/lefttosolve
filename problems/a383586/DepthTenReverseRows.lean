namespace DepthTenReverseRows

def rowNorm (a b c : Int) : Nat := a.natAbs + b.natAbs + c.natAbs

def basis (a b c : Int) : Bool :=
  ((a == 1) && (b == 0) && (c == 0)) ||
  ((a == 0) && (b == 1) && (c == 0)) ||
  ((a == 0) && (b == 0) && (c == 1))

def halfCheck (x : Int) (test : Int → Bool) : Bool :=
  x % 2 == 0 && test (x / 2)

def rowReachable : Nat → Int → Int → Int → Bool
  | 0, a, b, c => basis a b c
  | d + 1, a, b, c =>
    basis a b c ||
      (decide (rowNorm a b c ≤ 2^(d+1)) &&
        (halfCheck (a+b) (fun x => rowReachable d x b c) ||
         halfCheck (a+c) (fun x => rowReachable d x b c) ||
         halfCheck a (fun x => rowReachable d x b c) ||
         halfCheck (b+a) (fun y => rowReachable d a y c) ||
         halfCheck (b+c) (fun y => rowReachable d a y c) ||
         halfCheck b (fun y => rowReachable d a y c) ||
         halfCheck (c+a) (fun z => rowReachable d a b z) ||
         halfCheck (c+b) (fun z => rowReachable d a b z) ||
         halfCheck c (fun z => rowReachable d a b z)))

def excludesZeroRow (i : Nat) : Bool :=
  let a : Int := (i : Int) - 1024
  let b := ((-(1458 * a) * 3604 + 1024) % 5005) - 1024
  let c := -(1458*a + 1504*b) / 5005
  if rowNorm a b c == 0 || 1024 < rowNorm a b c then true
  else !rowReachable 10 a b c

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rowsExcluded : (List.range 2049).all excludesZeroRow = true := by
  decide +kernel

end DepthTenReverseRows
