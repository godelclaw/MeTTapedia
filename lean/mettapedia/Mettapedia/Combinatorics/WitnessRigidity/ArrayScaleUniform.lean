import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleFactor

/-!
# One threshold for all row capacities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem pair_upper (he : 0 < ε) :
    ∃ B : ℝ, ∀ n u : ℕ, 2 ≤ u → B < ratio n u → pairPrice n u < factor u + ε := by
  obtain ⟨b,hb,hh⟩ := flexible he
  obtain ⟨B,hB⟩ := eventual_pair hb (by positivity) (by linarith) hh
  have ht : ∀ᶠ D : ℝ in atTop, ∀ u ∈ Ico 2 (b*b),
      ∀ n : ℕ, D < ratio n u → pairPrice n u < factor u + ε := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    obtain ⟨D,hD⟩ := fixed (mem_Ico.mp hu).1 he
    filter_upwards [eventually_ge_atTop D] with y hy n hn
    exact hD n (hy.trans_lt hn)
  obtain ⟨D,hD⟩ := ht.exists
  refine ⟨max D B,fun n u hu hx => ?_⟩
  obtain ⟨hd,hb'⟩ := max_lt_iff.mp hx
  rcases lt_or_ge u (b*b) with h|h
  · exact hD _ (mem_Ico.mpr ⟨hu,h⟩) _ hd
  exact (hB n u hu hb' (width_ok hb h)).trans_le (add_le_add_left (one_le_factor hu) _)

theorem pair_count {I : Type} [Fintype I] {U : Finset (Finset I)}
    (hc : TwoFamilies.CoverTwo U) (hu : ∀ A ∈ U, A.card ≤ u) :
    Fintype.card I * (Fintype.card I - 1) ≤ U.card*(u*(u-1)) := by
  have hh : (univ : Finset I).offDiag ⊆ U.biUnion Finset.offDiag := by
    intro p hp
    obtain ⟨A,ha,hl,hr⟩ := hc _ _ (mem_offDiag.mp hp).2.2
    exact mem_biUnion.mpr ⟨A,ha,mem_offDiag.mpr ⟨hl,hr,(mem_offDiag.mp hp).2.2⟩⟩
  rw [← card_univ,Nat.mul_sub_one,← offDiag_card]
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro A ha
  rw [offDiag_card,← Nat.mul_sub_one]
  exact Nat.mul_le_mul (hu A ha) (Nat.sub_le_sub_right (hu A ha) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
