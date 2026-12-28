import MettapediaFourColor.StraightBranchWideWord

/-!
# Read charges in the cyclic order of the actual neighbours
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Wide

/-- At most four units in each position, including all transfers.
The direct contribution occupies a five, the transfer a seven. -/
theorem four_each (dh : 8 ≤ G.degree h) : receipt G h p ≤ 4 := by
  have off : G.degree h ≠ 7 := by omega
  by_cases dp : G.degree p = 5
  · rw [receipt, net_basic dp]
    simp only [bill, off, and_false, ↓reduceIte, Nat.cast_zero, zero_add]
    unfold supplement
    split_ifs <;> decide
  have bd : post G p h ≤ 4 := by
    unfold post
    split
    · exact Finset.sup_le fun i hi =>
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    exact Nat.zero_le _
  simpa [receipt, net, supplement, bill, dp, show post G h p = 0 by simp [post, off]]
    using (show (post G p h : ℤ) ≤ 4 by omega)

theorem large (dh : 10 ≤ G.degree h) :
    total G h ≤ 4 * (G.degree h : ℤ) := by
  have b := Finset.sum_le_sum (s := G.neighborFinset h) fun p _ =>
    four_each (p := p) (show 8 ≤ G.degree h by omega)
  simpa [total, Finset.sum_const, nsmul_eq_mul, mul_comm] using b

variable {n : ℕ} [NeZero n] {r : Fin n → W}

def fine (G : SimpleGraph W) [G.LocallyFinite] (r : Fin n → W) :=
  ∑ i, estimateAt G (r (i-1)) (r i) (r (i+1))

theorem coarse_bound :
    fine G r ≤ coarse (fun i => decide (G.degree (r i) = 5)) :=
  Finset.sum_le_sum fun _ _ => relax

variable [Finite W] (row : RimAt R h r)
include geo row

theorem rim (dh : 8 ≤ G.degree h) (diff : ∀ i : Fin n, i - 1 ≠ i + 1) :
    total G h ≤ fine G r := by
  have eq : total G h = ∑ i, receipt G h (r i) := by
    symm
    apply Finset.sum_bij (fun i _ => r i)
    · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
    · exact fun _ _ _ _ e => row.dist e
    · intro y hy
      obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
      exact ⟨i, Finset.mem_univ _, e⟩
    exact fun _ _ => rfl
  rw [eq]
  apply Finset.sum_le_sum
  intro i _
  have prev := row.edge geo.triangular (i-1)
  rw [sub_add_cancel] at prev
  exact high geo (row.spoke i) prev.symm (row.spoke _) (row.edge geo.triangular i)
    (row.spoke _) (row.dist.ne (diff i)) dh

theorem single (dh : 8 ≤ G.degree h) (i : Fin n)
    (dp : G.degree (r i) = 5) :
    pointer G (r i) (r (i-1)) + pointer G (r i) (r (i+1)) ≤ 2 + (excess G (r i) : ℤ) := by
  have prev := row.order (i-1)
  rw [sub_add_cancel] at prev
  unfold pointer excess
  split_ifs <;> first | decide |
    exact (absurd (double_arm geo dh dp prev (row.order i) ‹_› ‹_›) ‹_›)

omit geo [Finite W] in
theorem charges : ∑ i, (excess G (r i) : ℤ) = 2 * (marks G h : ℤ) := by
  have eq : ∑ i, (excess G (r i) : ℤ) = ∑ p ∈ G.neighborFinset h, (excess G p : ℤ) := by
    apply Finset.sum_bij (fun i _ => r i)
    · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
    · exact fun _ _ _ _ e => row.dist e
    · intro y hy
      obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
      exact ⟨i, Finset.mem_univ _, e⟩
    exact fun _ _ => rfl
  rw [eq, ← Nat.cast_sum]
  simp only [excess, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, marks, Nat.cast_mul,
    Nat.cast_ofNat]
  exact mul_comm _ _


end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
