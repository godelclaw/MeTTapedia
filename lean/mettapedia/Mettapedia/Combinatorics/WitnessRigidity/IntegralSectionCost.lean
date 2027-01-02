import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionRecovery
import Mathlib.Tactic.Abel

/-!
# Variation under addition and cancellation of unit atoms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

theorem variation_add (u v : Law V A) : variation (u+v) ≤ variation u + variation v := by
  unfold variation
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

theorem variation_sub (u v : Law V A) : variation (u-v) ≤ variation u + variation v := by
  unfold variation
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub _ _

theorem variation_scale (z : ℤ) (w : Law V A) : variation (z • w) = |z| * variation w := by
  unfold variation
  simp only [Pi.smul_apply]
  simp [abs_mul,mul_sum]

theorem variation_sum {I : Type*} (s : Finset I) (f : I → Law V A) :
    variation (∑ i ∈ s, f i) ≤ ∑ i ∈ s, variation (f i) := by
  unfold variation
  simp only [Finset.sum_apply]
  apply le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]

namespace Pair

theorem point_cost (i j : A) : variation (point i j) = 1 := single _

def swaps (o i : A) (s : Finset A) := ∑ x ∈ s, (point i x - point o x)

theorem swap_cost (o i : A) (s : Finset A) : variation (swaps o i s) ≤ (s.card : ℤ) * 2 := by
  apply (variation_sum s (fun x => point i x - point o x)).trans
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => (variation_sub _ _).trans (by rw [point_cost,point_cost]; decide)

variable [DecidableEq A]

theorem left_same (o : A) : left o o = point o o := by simp [left]

theorem left_ne {o i : A} (h : o ≠ i) :
    left o i = point i o + swaps o i ((univ.erase i).erase o) := by
  have he : o ∈ univ.erase i := mem_erase.mpr ⟨h,mem_univ _⟩
  rw [left,← add_sum_erase _ _ he,swaps]
  abel

theorem left_cost {o i : A} (h : o ≠ i) (hn : 3 ≤ Fintype.card A) :
    variation (left o i) ≤ 2 * (Fintype.card A : ℤ) - 3 := by
  rw [left_ne h]
  apply (variation_add _ _).trans
  have hh := swap_cost o i ((univ.erase i).erase o)
  rw [card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩),
    card_erase_of_mem (mem_univ i),card_univ] at hh
  rw [point_cost]
  omega

end Pair

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
