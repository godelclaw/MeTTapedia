import Mettapedia.Combinatorics.WitnessRigidity.ReadProductTransport
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCharge

/-!
# One weighted edit budget for every partition of the graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x z : Bits I} {w : Word I} {owner : I → J}

theorem right_edit (hi : i ∈ right side) (y z : Word I) :
    hit (draw G side y i ≠ draw G side z i) ≤ ∑ j ∈ nb G i, hit (y j ≠ z j) := by
  by_cases h : draw G side y i = draw G side z i
  · rw [hit_false (not_not.mpr h)]
    exact sum_nonneg (fun _ _ => hit_nonneg _)
  have he : ∃ j ∈ nb G i, y j ≠ z j := by
    by_contra! hh
    apply h
    apply Bool.eq_iff_iff.mpr
    rw [right_draw (mem_right.mp hi),right_draw (mem_right.mp hi),count_zero,count_zero]
    exact forall_congr' (fun j => forall_congr' (fun hj => by rw [hh j hj]))
  obtain ⟨j,hj,hz⟩ := he
  rw [hit_true h,← hit_true hz]
  exact single_le_sum (f := fun j => hit (y j ≠ z j)) (fun _ _ => hit_nonneg _) hj

theorem draw_lip (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (y z : Word I) :
    (∑ i, hit (draw G side y i ≠ draw G side z i)) ≤
      101 * ∑ i ∈ (right side)ᶜ, hit (y i ≠ z i) := by
  have he (i) (hi : i ∈ (right side)ᶜ) :
      hit (draw G side y i ≠ draw G side z i) ≤ hit (y i ≠ z i) := by
    have hh : side i = true := by simpa [mem_right] using hi
    by_cases h : y i = z i
    · simp [draw,hh,h]
    by_cases hz : draw G side y i = draw G side z i <;> simp [h,hz]
  have hl := (sum_le_sum (s := right side) (fun i hi => right_edit (G := G) hi y z)).trans
    (adjacent hs hd ha _ (fun _ => hit_nonneg _))
  rw [← sum_add_sum_compl (right side)]
  refine (add_le_add hl (sum_le_sum he)).trans_eq ?_
  rw [← mul_sum];ring

def bill (G : I → I → Prop) (side : I → Bool) (owner : I → J)
    (j : J) (y z : Word I) :=
  ∑ i ∈ part owner univ j, 100 * hit (draw G side y i ≠ draw G side z i)

def weight (side : I → Bool) (i : I) : ℝ := if i ∉ right side then 10100 else 0

theorem prices [Fintype J] (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (owner : I → J) :
    Prices (value G side owner) (bill G side owner) (weight side) := by
  refine ⟨fun i => by unfold weight;split <;> norm_num,?_,?_⟩
  · intro x z
    refine (score_lip hs hd ha _ _).trans_eq ?_
    rw [mul_sum,← sum_fiberwise _ owner]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
    simp only [assemble,(mem_filter.mp hi).2]
  · intro y z
    unfold bill ConflictHybrid.part edits weight
    rw [sum_fiberwise univ owner (fun i => 100*hit (draw G side y i ≠ draw G side z i)),← mul_sum]
    simp only [ite_mul,zero_mul,← sum_filter]
    rw [show (univ.filter fun i => i ∉ right side) = (right side)ᶜ by ext;simp,← mul_sum]
    linarith only [draw_lip hs hd ha y z]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
