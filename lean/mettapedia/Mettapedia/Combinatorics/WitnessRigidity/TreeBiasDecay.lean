import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasCost

/-!
# Decay for every subgraph and all common exterior conditions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

variable {P : Family V} {G H : Net V} {u v w z : V}
variable {q : V → V → ℝ} {γ : ℝ}

variable [Fintype V]

theorem Contract.decay (cost : Contract G q γ) (g : Clear G (2*k)) :
    Estimate G q γ k := by
  induction k with
  | zero =>
    intro H P u v h i j
    exact Near.trivial (avoid_pos _ _ _) (avoid_pos _ _ _) (by simpa using cost.base _ _ h.edge)
  | succ k ih =>
    intro H P u v h
    rw [Nat.mul_succ] at g h
    rw [pow_succ,mul_assoc]
    have shorter := g.shorter (show 2*k+1 ≤ 2*k+2 by omega)
    have prev : Estimate G q γ k := ih (g.shorter (by omega))
    have pos := pow_nonneg cost.pos k
    rcases cost.pay u v h.edge with le | ⟨w,unique,le⟩
    · have b := prev.pin_bound cost shorter (h.smaller (by omega))
      exact monotone (b.avoidance (mul_nonneg pos (cost.fee_nonneg _ _)))
        (avoid_pos _ _) (mul_le_mul_of_nonneg_left le pos)
    by_cases hw : w ∈ H.adj v
    · have only : H.adj v = {w} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr hw)
        rw [← unique]
        exact h.forward
      have b := prev.pin_bound cost shorter (h.down hw)
      have a := b.two (mul_nonneg pos (cost.fee_nonneg _ _)) (Net.link only h.free)
      exact monotone a (avoid_pos _ _) (by
        linarith only [mul_le_mul_of_nonneg_left le pos])
    have empty : H.adj v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have same := h.forward hi
      rw [unique,mem_singleton] at same
      exact hw (same ▸ hi)
    exact Net.leaf empty h.free (mul_nonneg pos (mul_nonneg cost.pos (cost.nonneg h.edge)))

theorem Contract.conditional (cost : Contract G q γ) (g : Clear G (2*k))
    (h : Cavity G H P (2*k) u v) (i : Colour) :
    avoid (H.good P) v i ≤ 2/3*(1+2*(γ^k * q u v)) * mass (H.good P) :=
  ColourBias.bound (cost.decay g h) (mul_nonneg (pow_nonneg cost.pos _) (cost.nonneg h.edge)) i

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
