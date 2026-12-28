import MettapediaFourColor.LocalPortDeploy

/-!
# Three consecutive triangles at a wheel seam
-/
namespace FourColor.Augment.Local.Port.Wheel.Layout
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k] (L : Layout n k)
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "Z" => L.z geo d degree profile ord
local notation "J" => puncture G d.fst

theorem span_step (i : Index n) (r : ℕ) (lt : r < L.width i) :
    Corner R (petal R d (-i)) (Z (L.slot i r + 1)) (Z (L.slot i r)) := by
  rw [← step,L.read geo d degree profile ord _ _ lt,L.read geo d degree profile ord _ _ lt.le]
  have h := RotationStarArc.corner R (atPetal geo d degree i) (L.width i + 2 - r)
  rw [show L.width i + 3 - (r+1) = L.width i + 2 - r by omega,
    show L.width i + 3 - r = (L.width i + 2 - r) + 1 by omega]
  exact h

theorem seam_path (i : Index n) :
    Corner R (Z (L.start i)) (Z (L.start i-1)) (petal R d (-(i-1))) ∧
    Corner R (Z (L.start i)) (petal R d (-(i-1))) (petal R d (-i)) ∧
    Corner R (Z (L.start i)) (petal R d (-i)) (Z (L.start i+1)) := by
  have pos := ord.positive (i-1)
  have prev := L.span_step geo d degree profile ord (i-1) (L.width (i-1) - 1) (by omega)
  have eq : L.slot (i-1) (L.width (i-1) - 1) + 1 = L.start i := by
    rw [← step,Nat.sub_add_cancel pos,ord.meet,sub_add_cancel]
  rw [eq,show L.slot (i-1) (L.width (i-1) - 1) = L.start i - 1 from
    eq_sub_iff_add_eq.mpr eq] at prev
  have next := L.span_step geo d degree profile ord i 0 (ord.positive i)
  rw [first] at next
  have mid : Corner R (petal R d (-(i-1))) (petal R d (-i)) (Z (L.start i)) := by
    have read := L.read_end geo d degree profile ord (i-1)
    rw [sub_add_cancel] at read
    have h := RotationStarArc.corner R (atPetal geo d degree (i-1)) 2
    change Corner R (petal R d (-(i-1))) (point geo d degree (i-1) 2)
      (point geo d degree (i-1) 3) at h
    rw [← read,point,around_two,show -(i-1)-1 = -i by abel] at h
    exact h
  exact ⟨Corner.rotate R geo.triangular prev,
    Corner.rotate R geo.triangular (Corner.rotate R geo.triangular mid),
    Corner.rotate R geo.triangular (Corner.rotate R geo.triangular next)⟩

theorem seam_in (i : Index n) (y : W) (xy : G.Adj (Z (L.start i)) y) (inside : y ∈ core G d.fst) :
    y = petal R d (-(i-1)) ∨ y = petal R d (-i) := by
  rcases inside with e|e
  · subst y
    exact ((L.outermost geo d degree profile ord _).1 (.inr xy.symm)).elim
  obtain ⟨t,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic degree e
  rw [seam_eq] at xy
  rcases (GeometricWheelIndependentHats.petal_seam_iff R geo d degree t (-i)).mp
    xy.symm with rfl|u
  · exact .inr rfl
  left
  rw [show -(i-1) = -i+1 by abel,← u]
  rfl

end
end FourColor.Augment.Local.Port.Wheel.Layout
