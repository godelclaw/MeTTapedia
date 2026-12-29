import Mettapedia.Combinatorics.WitnessRigidity.LabelSymmetry

/-!
# Sharpness even under full pairwise independence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {T : Type*} [Fintype T]

theorem tick_total (a : T) : (∑ i, tick (a = i)) = 1 := by simp [tick]

/-- Each pair of distinct positions has the uniform joint distribution. -/
theorem bucket_pair (ht : 2 ≤ Fintype.card T) {y z : T × T} (hy : y ≠ z)
    (a b : Option T) :
    (Fintype.card T + 1)^2 *
        (∑ w : Shuffle T, tick (bucket w y = a) * tick (bucket w z = b)) =
      Fintype.card (Shuffle T) := by
  by_cases hb : b = a
  · exact hb.symm ▸ bucket_distinct ht hy a
  let f := fun c => ∑ w : Shuffle T, tick (bucket w y = a) * tick (bucket w z = c)
  have he : (∑ c, f c) = ∑ w : Shuffle T, tick (bucket w y = a) := by
    unfold f
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    rw [tick_total,mul_one]
  have hu (c : Option T) (hc : c ≠ a) : f c = f b := by
    have hh := label_invariance (swap c b) y z a c
    rw [swap_apply_of_ne_of_ne hc.symm (Ne.symm hb),swap_apply_left] at hh
    exact hh
  rw [off_sum a hu,Fintype.card_option,Nat.add_sub_cancel] at he
  have ha : (Fintype.card T + 1)^2 * f a = Fintype.card (Shuffle T) :=
    bucket_distinct ht hy a
  have hh := bucket_uniform y a
  rw [← he] at hh
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card T by omega)
  change _ * (_ * f b) = _
  nlinarith only [ha,congrArg (fun x => (Fintype.card T + 1) * x) hh]

omit [Fintype T] in
theorem unused (w : Shuffle T) (y : T × T) : bucket w y ≠ w.2 none :=
  fun he => Option.some_ne_none _ (w.2.injective he)

theorem bucket_fails (w : Shuffle T) (d : T × T) :
    ¬ Complete (bucket w) (fun _ : Unit => univ) d := by
  intro h
  obtain ⟨y,_,_,he⟩ := h () (mem_univ _) (w.2 none)
  exact unused w y he

/-- Equality in the universal loss estimate for a single column. -/
theorem bucket_exact (T : Type*) [Fintype T] :
    (∑ p : Shuffle T × (T × T), tick (¬ Complete (bucket p.1) (fun _ : Unit => univ) p.2)) =
      Fintype.card (Shuffle T) * (Fintype.card Unit * (Fintype.card T)^2) := by
  simp [tick_true (bucket_fails _ _),Fintype.card_prod,sq]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
