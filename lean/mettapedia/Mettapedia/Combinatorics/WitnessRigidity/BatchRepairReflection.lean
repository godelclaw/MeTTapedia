import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairDelay

/-!
# Reflection and reversal preserve admissible steps
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def mirror (x : Clock) : Clock := fun i => finish i - x i

theorem flip (x : Clock) (i : ℕ) : drift (mirror x) i = -drift x i := by
  simp only [drift,mirror,finish,pow_succ]
  ring

theorem mirror_safe (hx : Safe n r x) : Safe n r (mirror x) := by
  refine ⟨?_,fun i hi => ?_,?_⟩
  · simpa only [bill,flip,Int.natAbs_neg] using hx.1
  · rw [flip,Int.natAbs_neg]
    exact hx.2.1 i hi
  change 0 ≤ (1:ℤ)-x 0 ∧ (1:ℤ)-x 0 ≤ 1
  have hh := hx.2.2
  omega

theorem flip_dist (n : ℕ) (x y : Clock) :
    distance₁ n (mirror y) (mirror x) = distance₁ n x y := by
  unfold distance₁
  apply sum_congr rfl
  intro i _
  rw [mirror,mirror,sub_sub_sub_cancel_left]

theorem reverse (h : Batch n r L x y) : Batch n r L (mirror y) (mirror x) :=
  ⟨mirror_safe h.right,mirror_safe h.left,fun i hi => sub_le_sub_left (h.grows i hi) _,
    (flip_dist n x y).trans_le h.size,fun hn => (flip_dist n x y).trans
      (h.single (fun he => hn (by rw [mirror,mirror,he])))⟩

theorem forward (h : Relation.TransGen (Early n L) x y) :
    Sweep n 1 L x y := by
  induction h with
  | single h => exact .single h.1
  | tail _ h ih => exact ih.tail h.1

theorem reflect (h : Sweep n r L x y) : Sweep n r L (mirror y) (mirror x) := by
  induction h with
  | single h => exact .single (reverse h)
  | tail _ h ih => exact (Relation.TransGen.single (reverse h)).trans ih

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
