import MettapediaFourColor.FanHoleUnaffected

/-!
# Separation survives a fan filling

No new edge incident to a centre outside the filled star is created.
This reflects adjacency at every such centre and preserves independence
of any remaining chosen centres, even when their boundary rings overlap.
-/

namespace FourColor.FanHoleStar

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))
  (v : FillVertex R d)
  (separate : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val)

include separate

theorem unaffected_source (x : FillDart (n := n) R d)
    (source : (filled R d geometry arity allowed boundary).vertOf x = v) :
    R.vertOf x.val = v.val := by
  have values := congrArg Subtype.val source
  change label (n := n) R d (R.vertOf x.val) = v.val at values
  rcases (label_preimage R d _ v).mp values with same | hub
  · exact same
  · exact False.elim (separate (hub.2 ▸ neighbour_adjacent R d (0 : Fin n)))

theorem unaffected_edge_reflected (w : FillVertex R d)
    (adjacent : (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Adj v w) :
    (rotationPrimalGraph R).Adj v.val w.val := by
  obtain ⟨x,source,target⟩ := adjacent
  have original_source := unaffected_source R d geometry arity allowed boundary v separate x source
  have away := unaffected_target R d geometry arity allowed boundary v separate x.val original_source
  have original_target := congrArg Subtype.val target
  change label (n := n) R d (R.vertOf (R.alpha x.val)) = w.val at original_target
  rw [label_retained R d ⟨_,away⟩] at original_target
  exact ⟨x.val,original_source,original_target⟩

theorem unaffected_edge_iff (w : FillVertex R d) :
    (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Adj v w ↔
      (rotationPrimalGraph R).Adj v.val w.val := by
  constructor
  · exact unaffected_edge_reflected R d geometry arity allowed boundary v separate w
  · intro adjacent
    have edge := edge_preserved_away R d geometry arity allowed boundary v.property w.property adjacent
    have first : vertexLabel (n := n) R d v.val = v := Subtype.ext (label_retained R d v)
    have second : vertexLabel (n := n) R d w.val = w := Subtype.ext (label_retained R d w)
    rwa [first,second] at edge

theorem unaffected_lift_source (x : R.D) (source : R.vertOf x = v.val) :
    (filled R d geometry arity allowed boundary).vertOf
      (unaffectedDart R d geometry arity allowed v separate x source) = v := by
  apply Subtype.ext
  change label (n := n) R d (R.vertOf x) = v.val
  rw [source,label_retained R d v]

end
end FourColor.FanHoleStar
