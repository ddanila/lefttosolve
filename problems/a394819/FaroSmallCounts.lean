import FaroTable

namespace A394819

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem patternCount_five_six : patternCount 5 6 = 86 := by decide +kernel

theorem patternCount_five_seven : patternCount 5 7 = 86 := by decide +kernel

theorem patternCount_six_six : patternCount 6 6 = 430 := by decide +kernel

theorem patternCount_six_seven : patternCount 6 7 = 430 := by decide +kernel

theorem split_parameters_encard : (canonicalFullWords 5 6).encard = 86 := by
  rw [canonicalFullWords_encard_eq_patternCount (by decide) (by decide), patternCount_five_six]
  rfl

theorem merge_parameters_encard : (canonicalFullWords 6 7).encard = 430 := by
  rw [canonicalFullWords_encard_eq_patternCount (by decide) (by decide), patternCount_six_seven]
  rfl

end A394819
