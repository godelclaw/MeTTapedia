import MettapediaFourColor.StraightBranchMixPentagon

/-!
# The cost of a missing reservation is paid at one of its wings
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

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Mix
open Port.Height.Flood

omit [Fintype W] in
theorem not_clean (tall : Tall G p) : ¬Clean G p := by
  obtain ⟨x, e, d⟩ := tall
  intro clean
  have := clean x e
  omega

theorem owed (no : ¬Triangle G p) : ¬ Border.owes G p z := by
  intro hit
  obtain ⟨zp, _, q, zq, pq, dq⟩ := in_band.mp hit.2.2.1
  exact no ⟨z, q, zp.symm, pq, zq, (mem_centre.mp hit.1).1, dq⟩

variable (ok : Clear R) (blocked : ¬ SmallMove geo)
include geo ok blocked

theorem branch_link (hit : Border.owes G p z) : Seven G p := by
  obtain ⟨zp, dp, q, zq, pq, dq⟩ := in_band.mp hit.2.2.1
  have dz := (mem_centre.mp hit.1).1
  have small := wing geo ok.still.guards blocked hit.2.1 hit.1 pq zp.symm zq.symm dp dq
  obtain ⟨r, rim, start⟩ := RimAt.around geo dz zp
  have px : G.Adj p (r 1) := by rw [← start]; exact rim.edge geo.triangular 0
  have py : G.Adj p (r 4) := by rw [← start]; exact (rim.edge geo.triangular 4).symm
  rcases hit.2.1 _ (rim.spoke 1) with a|a
  · rcases hit.2.1 _ (rim.spoke 4) with b|b
    · exact ((third zp.symm px dz a (rim.spoke 1).ne small py b).elim
        (rim.spoke 4).ne.symm (rim.dist.ne (by decide))).elim
    exact ⟨_,py,b⟩
  exact ⟨_,px,a⟩

theorem single_debt : (∑ z ∈ Fives G, Border.transfer G p z) ≤ 2 := by
  by_cases ex : ∃ z, Border.owes G p z
  · obtain ⟨z, op⟩ := ex
    rw [Finset.sum_eq_single z]
    · unfold Border.transfer
      split_ifs <;> decide
    · intro x _ ne
      have n : ¬ Border.owes G p x := fun u =>
        ne (Border.sole geo ok.still.guards blocked u op)
      simp [Border.transfer, n]
    intro bad
    exact (bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_centre.mp op.1).1⟩)).elim
  push Not at ex
  simp [Border.transfer, ex]

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
