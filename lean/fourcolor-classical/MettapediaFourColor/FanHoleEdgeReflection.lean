import MettapediaFourColor.FanHoleSeparation

/-! Every filled fan edge has an original edge or a literal apex-to-root preimage. -/
namespace FourColor.FanHoleStar
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness EulerianSphere
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

theorem edge_reflected_complete (v w : FillVertex R d)
    (adjacent : (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Adj v w) :
    (rotationPrimalGraph R).Adj v.val w.val ∨
      (neighbour (n := n) R d 0 = v.val ∧
        (rotationPrimalGraph R).Adj (R.vertOf d) w.val) ∨
      (neighbour (n := n) R d 0 = w.val ∧
        (rotationPrimalGraph R).Adj v.val (R.vertOf d)) := by
  obtain ⟨x,source,target⟩ := adjacent
  have first := congrArg Subtype.val source
  have second := congrArg Subtype.val target
  change label (n := n) R d (R.vertOf x.val) = v.val at first
  change label (n := n) R d (R.vertOf (R.alpha x.val)) = w.val at second
  rcases (label_preimage R d _ v).mp first with first | ⟨first,atRoot⟩
  · rcases (label_preimage R d _ w).mp second with second | ⟨second,atRoot⟩
    · exact Or.inl ⟨x.val,first,second⟩
    · exact Or.inr (Or.inr ⟨atRoot,⟨x.val,first,second⟩⟩)
  · rcases (label_preimage R d _ w).mp second with second | ⟨second,_⟩
    · exact Or.inr (Or.inl ⟨atRoot,⟨x.val,first,second⟩⟩)
    · exact (R.no_self_loops x.val (first.trans second.symm)).elim
end
end FourColor.FanHoleStar
