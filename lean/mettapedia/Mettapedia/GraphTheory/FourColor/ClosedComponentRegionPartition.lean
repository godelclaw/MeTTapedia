import Mettapedia.GraphTheory.FourColor.ComponentSupportTransport

/-! # Counting boundary-free components on two sides of a region

If no boundary-free component crosses a vertex region, each such component
lies wholly inside or wholly outside. Both carriers retain the same actual
component quotient; no paths or closed components are discarded.
-/

namespace Mettapedia.GraphTheory.FourColor.ClosedComponentRegionPartition

open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability ComponentSupportTransport

noncomputable section

variable {V E : Type*} [Finite V] (G : Multigraph V E) (B S : V → Prop)

def partitionEquiv
    (invariant : ∀ v, ClosedAt G B v → ∀ w, G.Reach v w → (S v ↔ S w)) :
    ClosedComponents G B ≃
      ClosedComponents G (fun v => B v ∨ ¬ S v) ⊕
      ClosedComponents G (fun v => B v ∨ S v) := by
  classical
  let root (q : ClosedComponents G B) : V := (Quotient.exists_rep q.val).choose
  have rooted (q : ClosedComponents G B) : Quotient.mk (componentSetoid G) (root q) = q.val :=
    (Quotient.exists_rep q.val).choose_spec
  have closed (q : ClosedComponents G B) : ClosedAt G B (root q) := by
    intro w path
    exact q.property w ((Quotient.sound path).symm.trans (rooted q))
  have sameSide (q : ClosedComponents G B) (v : V)
      (hv : Quotient.mk (componentSetoid G) v = q.val) : S (root q) ↔ S v :=
    invariant _ (closed q) _ (Quotient.exact ((rooted q).trans hv.symm))
  let forward (q : ClosedComponents G B) :
      ClosedComponents G (fun v => B v ∨ ¬ S v) ⊕
      ClosedComponents G (fun v => B v ∨ S v) :=
    if h : S (root q) then
      .inl ⟨q.val,fun v hv => not_or.mpr
        ⟨q.property v hv,not_not.mpr ((sameSide q v hv).mp h)⟩⟩
    else .inr ⟨q.val,fun v hv => not_or.mpr
        ⟨q.property v hv,fun inside => h ((sameSide q v hv).mpr inside)⟩⟩
  let backward :
      ClosedComponents G (fun v => B v ∨ ¬ S v) ⊕
      ClosedComponents G (fun v => B v ∨ S v) → ClosedComponents G B
    | .inl q => ⟨q.val,fun v hv hb => q.property v hv (.inl hb)⟩
    | .inr q => ⟨q.val,fun v hv hb => q.property v hv (.inl hb)⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro q
    dsimp only [forward]
    split_ifs <;> exact Subtype.ext rfl
  · intro q
    cases q with
    | inl q =>
      have inside : S (root (backward (.inl q))) := by
        by_contra outside
        exact q.property _ (rooted (backward (.inl q))) (.inr outside)
      dsimp only [forward]
      rw [dite_eq_left inside]
      exact congrArg Sum.inl (Subtype.ext rfl)
    | inr q =>
      have outside : ¬ S (root (backward (.inr q))) :=
        fun inside => q.property _ (rooted (backward (.inr q))) (.inr inside)
      dsimp only [forward]
      rw [dite_eq_right outside]
      exact congrArg Sum.inr (Subtype.ext rfl)

theorem card_partition
    (invariant : ∀ v, ClosedAt G B v → ∀ w, G.Reach v w → (S v ↔ S w)) :
    Nat.card (ClosedComponents G B) =
      Nat.card (ClosedComponents G (fun v => B v ∨ ¬ S v)) +
      Nat.card (ClosedComponents G (fun v => B v ∨ S v)) := by
  letI : Finite (ClosedComponents G (fun v => B v ∨ ¬ S v)) := by
    unfold ClosedComponents
    infer_instance
  letI : Finite (ClosedComponents G (fun v => B v ∨ S v)) := by
    unfold ClosedComponents
    infer_instance
  simpa only [Nat.card_sum] using Nat.card_congr (partitionEquiv G B S invariant)

end
end Mettapedia.GraphTheory.FourColor.ClosedComponentRegionPartition
