import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace A394500

/-- Checked residue representatives for the smallest prime bases. -/
private theorem cover2 (a : ℕ) (ha : a < 2 ^ 2) (hd : ¬ 2 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % 2 ^ 2 = a ∧ p + 2 ^ 2 ≤ 3786 := by
  interval_cases a
  · exfalso; norm_num at hd
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨3, by norm_num, by decide, by decide⟩

private theorem cover3 (a : ℕ) (ha : a < 3 ^ 2) (hd : ¬ 3 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % 3 ^ 2 = a ∧ p + 3 ^ 2 ≤ 3786 := by
  interval_cases a
  · exfalso; norm_num at hd
  · exact ⟨19, by norm_num, by decide, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨13, by norm_num, by decide, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩

private theorem cover5 (a : ℕ) (ha : a < 5 ^ 2) (hd : ¬ 5 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % 5 ^ 2 = a ∧ p + 5 ^ 2 ≤ 3786 := by
  interval_cases a
  · exfalso; norm_num at hd
  · exact ⟨101, by norm_num, by decide, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide⟩
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨31, by norm_num, by decide, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exact ⟨59, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨13, by norm_num, by decide, by decide⟩
  · exact ⟨89, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨41, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨43, by norm_num, by decide, by decide⟩
  · exact ⟨19, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨71, by norm_num, by decide, by decide⟩
  · exact ⟨47, by norm_num, by decide, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide⟩
  · exact ⟨149, by norm_num, by decide, by decide⟩

private theorem cover7 (a : ℕ) (ha : a < 7 ^ 2) (hd : ¬ 7 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % 7 ^ 2 = a ∧ p + 7 ^ 2 ≤ 3786 := by
  interval_cases a
  · exfalso; norm_num at hd
  · exact ⟨197, by norm_num, by decide, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide⟩
  · exact ⟨53, by norm_num, by decide, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨251, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨449, by norm_num, by decide, by decide⟩
  · exact ⟨107, by norm_num, by decide, by decide⟩
  · exact ⟨59, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨61, by norm_num, by decide, by decide⟩
  · exact ⟨13, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨113, by norm_num, by decide, by decide⟩
  · exact ⟨163, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨67, by norm_num, by decide, by decide⟩
  · exact ⟨19, by norm_num, by decide, by decide⟩
  · exact ⟨167, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨71, by norm_num, by decide, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide⟩
  · exact ⟨73, by norm_num, by decide, by decide⟩
  · exact ⟨613, by norm_num, by decide, by decide⟩
  · exact ⟨173, by norm_num, by decide, by decide⟩
  · exact ⟨223, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exact ⟨79, by norm_num, by decide, by decide⟩
  · exact ⟨31, by norm_num, by decide, by decide⟩
  · exact ⟨179, by norm_num, by decide, by decide⟩
  · exact ⟨131, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨281, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨283, by norm_num, by decide, by decide⟩
  · exact ⟨137, by norm_num, by decide, by decide⟩
  · exact ⟨89, by norm_num, by decide, by decide⟩
  · exact ⟨41, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨43, by norm_num, by decide, by decide⟩
  · exact ⟨191, by norm_num, by decide, by decide⟩
  · exact ⟨241, by norm_num, by decide, by decide⟩
  · exact ⟨193, by norm_num, by decide, by decide⟩
  · exact ⟨47, by norm_num, by decide, by decide⟩
  · exact ⟨97, by norm_num, by decide, by decide⟩

private theorem cover11 (a : ℕ) (ha : a < 11 ^ 2) (hd : ¬ 11 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % 11 ^ 2 = a ∧ p + 11 ^ 2 ≤ 3786 := by
  interval_cases a
  · exfalso; norm_num at hd
  · exact ⟨727, by norm_num, by decide, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide⟩
  · exact ⟨367, by norm_num, by decide, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨127, by norm_num, by decide, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact ⟨613, by norm_num, by decide, by decide⟩
  · exact ⟨251, by norm_num, by decide, by decide⟩
  · exact ⟨131, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨617, by norm_num, by decide, by decide⟩
  · exact ⟨13, by norm_num, by decide, by decide⟩
  · exact ⟨619, by norm_num, by decide, by decide⟩
  · exact ⟨257, by norm_num, by decide, by decide⟩
  · exact ⟨137, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨139, by norm_num, by decide, by decide⟩
  · exact ⟨19, by norm_num, by decide, by decide⟩
  · exact ⟨383, by norm_num, by decide, by decide⟩
  · exact ⟨263, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨23, by norm_num, by decide, by decide⟩
  · exact ⟨1597, by norm_num, by decide, by decide⟩
  · exact ⟨509, by norm_num, by decide, by decide⟩
  · exact ⟨389, by norm_num, by decide, by decide⟩
  · exact ⟨269, by norm_num, by decide, by decide⟩
  · exact ⟨149, by norm_num, by decide, by decide⟩
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exact ⟨151, by norm_num, by decide, by decide⟩
  · exact ⟨31, by norm_num, by decide, by decide⟩
  · exact ⟨1847, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨397, by norm_num, by decide, by decide⟩
  · exact ⟨277, by norm_num, by decide, by decide⟩
  · exact ⟨157, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨401, by norm_num, by decide, by decide⟩
  · exact ⟨281, by norm_num, by decide, by decide⟩
  · exact ⟨887, by norm_num, by decide, by decide⟩
  · exact ⟨41, by norm_num, by decide, by decide⟩
  · exact ⟨163, by norm_num, by decide, by decide⟩
  · exact ⟨43, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨1013, by norm_num, by decide, by decide⟩
  · exact ⟨167, by norm_num, by decide, by decide⟩
  · exact ⟨47, by norm_num, by decide, by decide⟩
  · exact ⟨653, by norm_num, by decide, by decide⟩
  · exact ⟨1259, by norm_num, by decide, by decide⟩
  · exact ⟨1381, by norm_num, by decide, by decide⟩
  · exact ⟨293, by norm_num, by decide, by decide⟩
  · exact ⟨173, by norm_num, by decide, by decide⟩
  · exact ⟨53, by norm_num, by decide, by decide⟩
  · exact ⟨659, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨419, by norm_num, by decide, by decide⟩
  · exact ⟨541, by norm_num, by decide, by decide⟩
  · exact ⟨179, by norm_num, by decide, by decide⟩
  · exact ⟨59, by norm_num, by decide, by decide⟩
  · exact ⟨181, by norm_num, by decide, by decide⟩
  · exact ⟨61, by norm_num, by decide, by decide⟩
  · exact ⟨1151, by norm_num, by decide, by decide⟩
  · exact ⟨547, by norm_num, by decide, by decide⟩
  · exact ⟨911, by norm_num, by decide, by decide⟩
  · exact ⟨307, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨67, by norm_num, by decide, by decide⟩
  · exact ⟨431, by norm_num, by decide, by decide⟩
  · exact ⟨311, by norm_num, by decide, by decide⟩
  · exact ⟨191, by norm_num, by decide, by decide⟩
  · exact ⟨71, by norm_num, by decide, by decide⟩
  · exact ⟨193, by norm_num, by decide, by decide⟩
  · exact ⟨73, by norm_num, by decide, by decide⟩
  · exact ⟨1163, by norm_num, by decide, by decide⟩
  · exact ⟨317, by norm_num, by decide, by decide⟩
  · exact ⟨197, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨199, by norm_num, by decide, by decide⟩
  · exact ⟨79, by norm_num, by decide, by decide⟩
  · exact ⟨443, by norm_num, by decide, by decide⟩
  · exact ⟨1049, by norm_num, by decide, by decide⟩
  · exact ⟨929, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exact ⟨1657, by norm_num, by decide, by decide⟩
  · exact ⟨569, by norm_num, by decide, by decide⟩
  · exact ⟨449, by norm_num, by decide, by decide⟩
  · exact ⟨571, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨89, by norm_num, by decide, by decide⟩
  · exact ⟨211, by norm_num, by decide, by decide⟩
  · exact ⟨1301, by norm_num, by decide, by decide⟩
  · exact ⟨1181, by norm_num, by decide, by decide⟩
  · exact ⟨577, by norm_num, by decide, by decide⟩
  · exact ⟨457, by norm_num, by decide, by decide⟩
  · exact ⟨337, by norm_num, by decide, by decide⟩
  · exact ⟨701, by norm_num, by decide, by decide⟩
  · exact ⟨97, by norm_num, by decide, by decide⟩
  · exact ⟨461, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨463, by norm_num, by decide, by decide⟩
  · exact ⟨101, by norm_num, by decide, by decide⟩
  · exact ⟨223, by norm_num, by decide, by decide⟩
  · exact ⟨103, by norm_num, by decide, by decide⟩
  · exact ⟨467, by norm_num, by decide, by decide⟩
  · exact ⟨347, by norm_num, by decide, by decide⟩
  · exact ⟨227, by norm_num, by decide, by decide⟩
  · exact ⟨107, by norm_num, by decide, by decide⟩
  · exact ⟨229, by norm_num, by decide, by decide⟩
  · exact ⟨109, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨353, by norm_num, by decide, by decide⟩
  · exact ⟨233, by norm_num, by decide, by decide⟩
  · exact ⟨113, by norm_num, by decide, by decide⟩
  · exact ⟨719, by norm_num, by decide, by decide⟩
  · exact ⟨599, by norm_num, by decide, by decide⟩
  · exact ⟨479, by norm_num, by decide, by decide⟩
  · exact ⟨359, by norm_num, by decide, by decide⟩
  · exact ⟨239, by norm_num, by decide, by decide⟩
  · exact ⟨1087, by norm_num, by decide, by decide⟩
  · exact ⟨241, by norm_num, by decide, by decide⟩

private theorem cover13 (a : ℕ) (ha : a < 13 ^ 2) (hd : ¬ 13 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % 13 ^ 2 = a ∧ p + 13 ^ 2 ≤ 3786 := by
  interval_cases a
  · exfalso; norm_num at hd
  · exact ⟨677, by norm_num, by decide, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide⟩
  · exact ⟨173, by norm_num, by decide, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨2203, by norm_num, by decide, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact ⟨853, by norm_num, by decide, by decide⟩
  · exact ⟨347, by norm_num, by decide, by decide⟩
  · exact ⟨179, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨181, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨521, by norm_num, by decide, by decide⟩
  · exact ⟨353, by norm_num, by decide, by decide⟩
  · exact ⟨523, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨863, by norm_num, by decide, by decide⟩
  · exact ⟨19, by norm_num, by decide, by decide⟩
  · exact ⟨1879, by norm_num, by decide, by decide⟩
  · exact ⟨359, by norm_num, by decide, by decide⟩
  · exact ⟨191, by norm_num, by decide, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide⟩
  · exact ⟨193, by norm_num, by decide, by decide⟩
  · exact ⟨701, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨2393, by norm_num, by decide, by decide⟩
  · exact ⟨197, by norm_num, by decide, by decide⟩
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exact ⟨199, by norm_num, by decide, by decide⟩
  · exact ⟨31, by norm_num, by decide, by decide⟩
  · exact ⟨877, by norm_num, by decide, by decide⟩
  · exact ⟨709, by norm_num, by decide, by decide⟩
  · exact ⟨541, by norm_num, by decide, by decide⟩
  · exact ⟨373, by norm_num, by decide, by decide⟩
  · exact ⟨881, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨883, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨547, by norm_num, by decide, by decide⟩
  · exact ⟨41, by norm_num, by decide, by decide⟩
  · exact ⟨211, by norm_num, by decide, by decide⟩
  · exact ⟨43, by norm_num, by decide, by decide⟩
  · exact ⟨2579, by norm_num, by decide, by decide⟩
  · exact ⟨383, by norm_num, by decide, by decide⟩
  · exact ⟨1229, by norm_num, by decide, by decide⟩
  · exact ⟨47, by norm_num, by decide, by decide⟩
  · exact ⟨1231, by norm_num, by decide, by decide⟩
  · exact ⟨1063, by norm_num, by decide, by decide⟩
  · exact ⟨557, by norm_num, by decide, by decide⟩
  · exact ⟨389, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨53, by norm_num, by decide, by decide⟩
  · exact ⟨223, by norm_num, by decide, by decide⟩
  · exact ⟨1069, by norm_num, by decide, by decide⟩
  · exact ⟨563, by norm_num, by decide, by decide⟩
  · exact ⟨733, by norm_num, by decide, by decide⟩
  · exact ⟨227, by norm_num, by decide, by decide⟩
  · exact ⟨59, by norm_num, by decide, by decide⟩
  · exact ⟨229, by norm_num, by decide, by decide⟩
  · exact ⟨61, by norm_num, by decide, by decide⟩
  · exact ⟨569, by norm_num, by decide, by decide⟩
  · exact ⟨401, by norm_num, by decide, by decide⟩
  · exact ⟨233, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨911, by norm_num, by decide, by decide⟩
  · exact ⟨67, by norm_num, by decide, by decide⟩
  · exact ⟨3617, by norm_num, by decide, by decide⟩
  · exact ⟨1759, by norm_num, by decide, by decide⟩
  · exact ⟨239, by norm_num, by decide, by decide⟩
  · exact ⟨71, by norm_num, by decide, by decide⟩
  · exact ⟨241, by norm_num, by decide, by decide⟩
  · exact ⟨73, by norm_num, by decide, by decide⟩
  · exact ⟨919, by norm_num, by decide, by decide⟩
  · exact ⟨751, by norm_num, by decide, by decide⟩
  · exact ⟨1259, by norm_num, by decide, by decide⟩
  · exact ⟨1091, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨79, by norm_num, by decide, by decide⟩
  · exact ⟨587, by norm_num, by decide, by decide⟩
  · exact ⟨419, by norm_num, by decide, by decide⟩
  · exact ⟨251, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exact ⟨929, by norm_num, by decide, by decide⟩
  · exact ⟨761, by norm_num, by decide, by decide⟩
  · exact ⟨593, by norm_num, by decide, by decide⟩
  · exact ⟨1439, by norm_num, by decide, by decide⟩
  · exact ⟨257, by norm_num, by decide, by decide⟩
  · exact ⟨89, by norm_num, by decide, by decide⟩
  · exact ⟨1949, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨599, by norm_num, by decide, by decide⟩
  · exact ⟨431, by norm_num, by decide, by decide⟩
  · exact ⟨263, by norm_num, by decide, by decide⟩
  · exact ⟨433, by norm_num, by decide, by decide⟩
  · exact ⟨941, by norm_num, by decide, by decide⟩
  · exact ⟨97, by norm_num, by decide, by decide⟩
  · exact ⟨1619, by norm_num, by decide, by decide⟩
  · exact ⟨1451, by norm_num, by decide, by decide⟩
  · exact ⟨269, by norm_num, by decide, by decide⟩
  · exact ⟨101, by norm_num, by decide, by decide⟩
  · exact ⟨271, by norm_num, by decide, by decide⟩
  · exact ⟨103, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨443, by norm_num, by decide, by decide⟩
  · exact ⟨613, by norm_num, by decide, by decide⟩
  · exact ⟨107, by norm_num, by decide, by decide⟩
  · exact ⟨277, by norm_num, by decide, by decide⟩
  · exact ⟨109, by norm_num, by decide, by decide⟩
  · exact ⟨617, by norm_num, by decide, by decide⟩
  · exact ⟨449, by norm_num, by decide, by decide⟩
  · exact ⟨281, by norm_num, by decide, by decide⟩
  · exact ⟨113, by norm_num, by decide, by decide⟩
  · exact ⟨283, by norm_num, by decide, by decide⟩
  · exact ⟨1129, by norm_num, by decide, by decide⟩
  · exact ⟨1637, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨1301, by norm_num, by decide, by decide⟩
  · exact ⟨457, by norm_num, by decide, by decide⟩
  · exact ⟨1303, by norm_num, by decide, by decide⟩
  · exact ⟨797, by norm_num, by decide, by decide⟩
  · exact ⟨967, by norm_num, by decide, by decide⟩
  · exact ⟨461, by norm_num, by decide, by decide⟩
  · exact ⟨293, by norm_num, by decide, by decide⟩
  · exact ⟨463, by norm_num, by decide, by decide⟩
  · exact ⟨971, by norm_num, by decide, by decide⟩
  · exact ⟨127, by norm_num, by decide, by decide⟩
  · exact ⟨1987, by norm_num, by decide, by decide⟩
  · exact ⟨467, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨131, by norm_num, by decide, by decide⟩
  · exact ⟨977, by norm_num, by decide, by decide⟩
  · exact ⟨809, by norm_num, by decide, by decide⟩
  · exact ⟨641, by norm_num, by decide, by decide⟩
  · exact ⟨811, by norm_num, by decide, by decide⟩
  · exact ⟨643, by norm_num, by decide, by decide⟩
  · exact ⟨137, by norm_num, by decide, by decide⟩
  · exact ⟨307, by norm_num, by decide, by decide⟩
  · exact ⟨139, by norm_num, by decide, by decide⟩
  · exact ⟨647, by norm_num, by decide, by decide⟩
  · exact ⟨479, by norm_num, by decide, by decide⟩
  · exact ⟨311, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨313, by norm_num, by decide, by decide⟩
  · exact ⟨821, by norm_num, by decide, by decide⟩
  · exact ⟨653, by norm_num, by decide, by decide⟩
  · exact ⟨823, by norm_num, by decide, by decide⟩
  · exact ⟨317, by norm_num, by decide, by decide⟩
  · exact ⟨149, by norm_num, by decide, by decide⟩
  · exact ⟨2347, by norm_num, by decide, by decide⟩
  · exact ⟨151, by norm_num, by decide, by decide⟩
  · exact ⟨659, by norm_num, by decide, by decide⟩
  · exact ⟨491, by norm_num, by decide, by decide⟩
  · exact ⟨661, by norm_num, by decide, by decide⟩
  · exact ⟨2521, by norm_num, by decide, by decide⟩
  · exfalso; norm_num at hd
  · exact ⟨157, by norm_num, by decide, by decide⟩
  · exact ⟨2017, by norm_num, by decide, by decide⟩
  · exact ⟨1511, by norm_num, by decide, by decide⟩
  · exact ⟨2357, by norm_num, by decide, by decide⟩
  · exact ⟨499, by norm_num, by decide, by decide⟩
  · exact ⟨331, by norm_num, by decide, by decide⟩
  · exact ⟨163, by norm_num, by decide, by decide⟩
  · exact ⟨1009, by norm_num, by decide, by decide⟩
  · exact ⟨503, by norm_num, by decide, by decide⟩
  · exact ⟨673, by norm_num, by decide, by decide⟩
  · exact ⟨167, by norm_num, by decide, by decide⟩
  · exact ⟨337, by norm_num, by decide, by decide⟩

theorem cover_small (q a : ℕ) (hq : q.Prime) (hq17 : q < 17)
    (ha : a < q ^ 2) (hd : ¬ q ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p + q ^ 2 ≤ 3786 := by
  interval_cases q
  all_goals
    first
    | exact cover2 a ha hd
    | exact cover3 a ha hd
    | exact cover5 a ha hd
    | exact cover7 a ha hd
    | exact cover11 a ha hd
    | exact cover13 a ha hd
    | norm_num at hq

end A394500

#print axioms A394500.cover_small
