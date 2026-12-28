import MettapediaFourColor.LocalPortChamberOdd

/-!
# One round exchanges any union of whole components of one difference
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

structure Round (H : SimpleGraph W) (p q : W → Ink) (d : Ink) : Prop where
  nz : d ≠ 0
  start : Vertex.Proper H p
  last : Vertex.Proper H q
  step : ∀ i, p i = q i ∨ p i + d = q i

theorem Round.preserves (h : Round H p q d) {x y : W} (edge : H.Adj x y) :
    p x + p y = d ↔ q x + q y = d :=
  (show ∀ x y s t d : Ink, x ≠ y → s ≠ t → (x = s ∨ x+d = s) → (y = t ∨ y+d = t) →
    (x+y = d ↔ s+t = d) by decide +kernel) _ _ _ _ _ (h.start edge) (h.last edge)
    (h.step x) (h.step y)

theorem Round.route [Finite W] (h : Round H p q d) : Vertex.Route H p q :=
  Vertex.translate h.start h.nz h.step (fun _ _ edge => h.preserves edge)

theorem Round.fixed (h : Round H p q d) (i : W) : bit d (p i) = bit d (q i) := by
  rcases h.step i with s|s
  · rw [s]
  rw [← s,same_bit]

theorem round_iff (nz : d ≠ 0) : Round H p q d ↔
    Vertex.Proper H p ∧ Vertex.Proper H q ∧ ∀ i, bit d (p i) = bit d (q i) := by
  refine ⟨fun h => ⟨h.start,h.last,h.fixed⟩,?_⟩
  rintro ⟨u,v,c⟩
  exact ⟨nz,u,v,fun i =>
    (show ∀ d x y : Ink, d ≠ 0 → bit d x = bit d y → x = y ∨ x+d = y
      by decide +kernel) _ _ _ nz (c i)⟩

theorem Round.restrict (h : Round G p q d) (sub : H ≤ G) : Round H p q d :=
  ⟨h.nz,fun _ _ a => h.start (sub a),fun _ _ a => h.last (sub a),h.step⟩

theorem Round.single {x : W} (hp : Vertex.Proper H p) (nz : d ≠ 0) :
    Round H p (Vertex.flip H p d x) d := by
  refine ⟨nz,hp,Vertex.flip_proper hp,fun i => ?_⟩
  unfold Vertex.flip
  split <;> simp

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
