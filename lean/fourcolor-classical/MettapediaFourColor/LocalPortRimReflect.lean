import MettapediaFourColor.LocalPortRimMirror
import MettapediaFourColor.LocalPortSeamRestore

/-!
# Reflecting a wheel law with one movable seam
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

open RimStep
variable {T : Layout n k}

theorem reflected (a : Index n) (b : Fin k)
    (matchSlots : ∀ i, ∀ t : Fin (T.width i + 1), L.Joined (a-i) (b-T.slot i t.val))
    (v : Word k) (win : L.Ready v) : T.Ready (RimStep.flip b v) := by
  obtain ⟨c,x,h⟩ := win
  refine ⟨c,fun i => x (a-i),fun i => ⟨(h _).1,?_,?_⟩⟩
  · have ne := (h (a-i-1)).2.1
    rw [sub_add_cancel] at ne
    change x (a-i) ≠ x (a-(i+1))
    rw [← sub_sub]
    exact ne.symm
  intro t
  obtain ⟨u,eq⟩ := matchSlots i t
  change x (a-i) ≠ v (b-T.slot i t.val)
  rw [← eq]
  exact (h _).2.2 u

theorem flip_via (a : Index n) (b : Fin k)
    (matchSlots : ∀ i, ∀ t : Fin (T.width i + 1), L.Joined (a-i) (b-T.slot i t.val))
    (i j : Index n) (align : T.start j = b - L.start i) (win : L.Via i) :
    T.Via j := by
  unfold Via
  rw [align]
  exact flip_rule b (L.reflected a b matchSlots) win

end
end FourColor.Augment.Local.Port.Wheel.Layout
