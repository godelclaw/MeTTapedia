import Mettapedia.Combinatorics.WitnessRigidity.PercentOdds

/-!
# Three-point laws from a balance equation with arbitrary positive odds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {F S U : Finset I}
variable {m : Bits I → ℝ} {a : ℝ} {x y z : Bits I} {i j : I}

omit [Fintype I] in
theorem local_weight (ha : 0 < a) (x : Bits I) (S : Finset I) (i j : I) :
    localMass (1/(a+1)) x i j S =
      (a * pairPrice x S i j false false + pairPrice x S i j true false +
        pairPrice x S i j false true) / (a+2) := by
  by_cases hu : i ∈ S <;> by_cases hv : j ∈ S <;> cases hx : x i <;> cases hy : x j <;>
    simp [localMass,pairPrice,accepts,marginal,hu,hv,hx,hy] <;> field_simp <;> ring

theorem Law.table (h : Law G F z a m) (he : G i j) (g : Bool → Bool → ℝ)
    (f : Bits I → ℝ) :
    (∑ y, g (y i) (y j) * (m y * f y)) =
      g false false * (∑ y, m y * (Quiet i y * (Quiet j y * f y))) +
      g true false * (∑ y, m y * (bit i y * f y)) +
      g false true * (∑ y, m y * (bit j y * f y)) := by
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : m y = 0
  · simp [hy]
  cases hi : y i <;> cases hj : y j <;> simp [hi,hj,Quiet,bit]
  exact ((h.support hy).1 he hi hj).elim

theorem Law.isolated (h : Law G F z a m) (ha : 0 < a) (hi : i ∉ F) (hj : j ∉ F)
    (ho : Available m G i j) (ho' : Available m G j i) (he : G i j) :
    Isolated m i j (1/(a+1)) := by
  intro x S f hf
  simp_rw [pair_test]
  rw [h.table he,h.pair hi ho he hf,h.mean ha hi hj ho ho' he hf,
    h.mean ha hj hi ho' ho (h.sym _ _ he) (away_flip hf),local_weight ha]
  ring

theorem Law.external (h : Law G F z a m) (hu : External G F z i j) :
    Available m G i j :=
  fun _ hx k hk hn => ((h.support hx).2 k (hu k hk hn).1).trans (hu k hk hn).2

theorem Law.bond (h : Law G F z a m) (ha : 0 < a) (hi : i ∉ F) (hj : j ∉ F)
    (hu : External G F z i j) (hv : External G F z j i) (he : G i j) :
    Isolated m i j (1/(a+1)) :=
  h.isolated ha hi hj (h.external hu) (h.external hv) he

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
