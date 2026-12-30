import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeExtension

/-!
# Comparing the two finite optima without changing the row cap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}

variable [Fintype I]


def minimum (I : Type) (u : ℕ) :=
  sInf {m | ∃ V : Finset (Finset I), Recognizes V u ∧ V.card = m}

theorem upper (hn : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    minimum I u ≤ arrayMinimum I u := by
  obtain ⟨V,hv,he,hw⟩ := array_min hn hu
  unfold minimum
  exact Nat.sInf_le ⟨V,recognizes hv hw,he⟩

theorem attained (hn : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    ∃ V : Finset (Finset I), Recognizes V u ∧ V.card = minimum I u := by
  obtain ⟨V,hv,he,hw⟩ := array_min hn hu
  exact Nat.sInf_mem (s := {m | ∃ V : Finset (Finset I), Recognizes V u ∧ V.card = m})
    ⟨_,V,recognizes hv hw,he⟩

theorem finite_gap (hn : 2 ≤ Fintype.card I) (hu : 2 ≤ u)
    (ht : minimum I u ≤ t^2) :
    arrayMinimum I u ≤ minimum I u+4*t := by
  obtain ⟨V,hv,he⟩ := attained hn hu
  obtain ⟨B,_,hb,hw,hc⟩ := hv.extend hn (by omega) (he.le.trans ht)
  rw [he] at hc
  exact (hb.at_least hw).trans hc

theorem baseline (hn : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    (ratio (Fintype.card I) u)^2 ≤ minimum I u := by
  obtain ⟨V,hv,he⟩ := attained hn hu
  have hp : (0:ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have he' : ((Fintype.card I:ℝ))^2 ≤ V.card*(u:ℝ)^2 := by exact_mod_cast hv.demand.pair
  rw [ratio,div_pow,div_le_iff₀ (by positivity),← he]
  exact he'

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
