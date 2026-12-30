import MettapediaFourColor.LocalPortDuplexCorners

/-!
# A candidate with 216 edge assignments supplies two smallest five-hole families
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}
variable [Fintype W] [G.LocallyFinite] {R : Data G}

structure Block (G : SimpleGraph W) [G.LocallyFinite] (R : Data G)
    (x y : W) (z : Fin 6 → W) (S : Finset (W → Ink)) : Prop where
  patch : PairPatch G x y z
  geo : WheelGeometricDomain.Data R
  con : G.Connected
  left : G.degree x = 5
  right : G.degree y = 5
  euler : Nat.card G.Dart + 12 = 6 * Fintype.card W
  cl : Moment.Closed (away2 G x y) S
  miss : ∀ q ∈ S, ¬ Vertex.Proper G q
  size : S.card = 13824

namespace Block
variable (l : Block G R x y z S)
include l

theorem rot : Block G R y x (Duplex.rot z) S :=
  ⟨half_turn l.patch,l.geo,l.con,l.right,l.left,l.euler,
    by rw [away2,Binary.Restore.swap]; exact l.cl,l.miss,l.size⟩

theorem mirror : Block G R x y (Duplex.mirror z) S :=
  ⟨reflect l.patch,l.geo,l.con,l.left,l.right,l.euler,l.cl,l.miss,l.size⟩

theorem census : Profile S z 768 := by
  obtain ⟨u,h⟩ := l.patch.measure l.cl l.miss
  have t := h.size
  rw [l.size] at t
  rwa [show (768 : ℤ) = u by omega]

theorem small : Small G R x (cap z y) (keep (holeAt G x) S) := by
  have h : away2 G x y ≤ holeAt G x := by rw [away2,Binary.Restore.swap]; exact sub _ _
  refine ⟨⟨saturation (corner_ring l.patch) (Binary.Restore.closed h l.cl)
    (fun p u => l.miss p (Binary.Restore.mem.mp u).1),l.geo,l.con,l.left,l.euler⟩,?_⟩
  obtain ⟨u,r,_,f⟩ := l.patch.split l.cl l.miss
  have t := r.size
  rw [l.size] at t
  omega

theorem attach_y (hp : p ∈ S) (h : Binary.Restore.arc false (p ∘ z) (p y)) :
    p ∈ keep (holeAt G x) S := by
  have ok := l.cl.good _ hp
  rw [away2,Binary.Restore.swap] at ok
  exact Binary.Restore.mem.mpr ⟨hp,(attach ok).mpr ((l.patch.second _ _).mpr h)⟩

theorem attach_x (hp : p ∈ S) (h : Binary.Restore.arc true (p ∘ z) (p x)) :
    p ∈ keep (holeAt G y) S :=
  l.rot.attach_y hp h

end Block

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
