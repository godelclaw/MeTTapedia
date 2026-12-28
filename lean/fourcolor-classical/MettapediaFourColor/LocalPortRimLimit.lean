import MettapediaFourColor.LocalPortRimReach

/-!
# A movable seam under arbitrary shortening away from the seam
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

include geo in
omit [Finite W] in
theorem shorten {l : ℕ} [NeZero l] {T : Layout n l} (N : Row.Numbered T) (i : Index n)
    (win : T.Via i)
    (low : ∀ a : Index n, G.degree (petal R d (-a)) ≤ T.width a + 4)
    (left : G.degree (petal R d (-(i-1))) = T.width (i-1) + 4)
    (right : G.degree (petal R d (-i)) = T.width i + 4 ∨ 6 ≤ G.degree (petal R d (-i))) :
    ∃ r : ℕ, ∃ _nz : NeZero r, ∃ E : Layout n r,
      (∀ a : Index n, G.degree (petal R d (-a)) = E.width a + 4) ∧ E.Ordered ∧ E.ShortVia i := by
  let u := fun a : Index n => G.degree (petal R d (-a)) - 4
  let r := ∑ a, u a
  have bot (a : Index n) := geo.minimum_degree (petal R d (-a))
  have eq (a : Index n) : G.degree (petal R d (-a)) = u a + 4 :=
    (Nat.sub_add_cancel (by have := bot a; omega)).symm
  have pos (a : Index n) : 0 < u a := by have := bot a; have := eq a; omega
  have d0 (a) : u a ≤ T.width a := by have := low a; have := eq a; omega
  let _ : NeZero r := ⟨(Finset.sum_pos (fun a _ => pos a) Finset.univ_nonempty).ne'⟩
  have f : Row.Fits u r := ⟨pos,rfl⟩
  refine ⟨r,inferInstance,Row.shell u r,eq,Row.ordered f,
    Row.via_short f N.fits d0 i ?_ ?_ ?_⟩
  · have := eq (i-1)
    omega
  · have := eq i
    omega
  rwa [N.eq]

end
end FourColor.Augment.Local.Port.Wheel.Layout
