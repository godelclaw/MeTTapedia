import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairJump

/-!
# Monotone batches with a single isolated first tick
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


structure Batch (n r L : ℕ) (x y : Clock) : Prop where
  left : Safe n r x
  right : Safe n r y
  grows : ∀ i ≤ n, x i ≤ y i
  size : distance₁ n x y ≤ L
  single : x 0 ≠ y 0 → distance₁ n x y = 1

abbrev Sweep (n r L : ℕ) := Relation.TransGen (Batch n r L)

theorem prepend (n : ℕ) (x y : Clock) :
    distance₁ (n+1) x y =
      (y 0 - x 0).natAbs + distance₁ n (fun i => x (i+1)) (fun i => y (i+1)) := by
  rw [distance₁,Fin.sum_univ_succ]
  rfl

theorem node_dist (n : ℕ) (x y : Clock) (a c d j : ℤ) :
    distance₁ (n+2) (node a c j x) (node a d j y) =
      (d-c).natAbs + distance₁ n x y := by
  rw [prepend,prepend]
  simp only [node,sub_self,Int.natAbs_zero,zero_add]
  congr 1
  unfold distance₁
  apply sum_congr rfl
  intro i _
  simp

theorem center_batch (hr : 0 < r) (hL : 0 < L) (n : ℕ) :
    Batch (n+2) (r+1) L (quarter 1 finish) (quarter 2 0) := by
  have hh := center n
  have hb := hh.protectedHead (by decide)
  exact ⟨⟨hb.1.trans (by omega),hh.left.2⟩,⟨hb.2.trans (by omega),hh.right.2⟩,
    hh.tick.ordered,hh.tick.unit.trans_le hL,fun _ => hh.tick.unit⟩

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
