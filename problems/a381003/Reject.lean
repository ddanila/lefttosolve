import Verified

/-!
# Negative tests for the prefix certificate

These use only closed kernel evaluations. In each test a genuine check
succeeds before the indicated change and fails after it.
-/

namespace A381003.Prefix

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- At the first free site whose minimum exceeds one, the four smaller
values need specific contradictions. Erasing the derivations must fail. -/
theorem missing_log : tab.check 36 = true ∧
    ({tab with trace := put tab.trace 36 0} : Cert).check 36 = false := by
  decide +kernel

/-- A positive entry with itself as its purported evidence cannot pass. -/
theorem circular : tab.check 2 = true ∧
    ({tab with entry := put tab.entry 2 ((tab.entry 2 % 2^36) + 2 * 2^36)} : Cert).check 2 = false := by
  decide +kernel

/-- Changing the digit alone leaves the certificate valid, but the
comparison in passing must reject the new digit. -/
theorem wrong_digit : passing 5853 = true ∧
    (tab.check 5853 && (decide (10000 < 5853) || tab.val 5853 == 580)) = false := by
  decide +kernel

end A381003.Prefix
