import Mettapedia.GraphTheory.FourColor.BoundarySmallCutViability

/-! # Closed components outside a changed region persist

If two graphs have the same steps and boundary predicate at every vertex
outside a region, a component avoiding that region transports exactly.
If every boundary-free component avoids the region in both graphs, their
boundary-free component carriers are equivalent. The graphs can have
different edge identifiers; their common vertices and actual paths remain.
-/

namespace Mettapedia.GraphTheory.FourColor.ComponentSupportTransport

open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability

noncomputable section

variable {V E F : Type*} (G : Multigraph V E) (H : Multigraph V F)
  (B C S : V → Prop)

def ClosedAt (v : V) : Prop := ∀ w, G.Reach v w → ¬ B w

def ClosedComponents :=
  {q : Quotient (componentSetoid G) // ∀ v, Quotient.mk (componentSetoid G) v = q → ¬ B v}

theorem reach_iff_of_avoiding (v : V)
    (avoids : ∀ w, G.Reach v w → ¬ S w)
    (localSteps : ∀ u, ¬ S u → ∀ w, G.Step u w ↔ H.Step u w) (w : V) :
    G.Reach v w ↔ H.Reach v w := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | @tail u w prior step ih =>
      exact ih.tail ((localSteps u (avoids u prior) w).mp step)
  · intro path
    induction path with
    | refl => exact .refl
    | @tail u w _ step ih =>
      exact ih.tail ((localSteps u (avoids u ih) w).mpr step)

theorem closedAt_of_avoiding (v : V) (closed : ClosedAt G B v)
    (avoids : ∀ w, G.Reach v w → ¬ S w)
    (localSteps : ∀ u, ¬ S u → ∀ w, G.Step u w ↔ H.Step u w)
    (localBoundary : ∀ u, ¬ S u → (B u ↔ C u)) : ClosedAt H C v := by
  intro w path boundary
  have original := (reach_iff_of_avoiding G H S v avoids localSteps w).mpr path
  exact closed w original ((localBoundary w (avoids w original)).mpr boundary)

/-- A component meets the changed region before a local modification
exactly when its component at the same root meets it afterwards. This
does not assert that the components have the same vertices in the region. -/
theorem meets_region_iff (v : V)
    (localSteps : ∀ u, ¬ S u → ∀ w, G.Step u w ↔ H.Step u w) :
    (∃ w, G.Reach v w ∧ S w) ↔ (∃ w, H.Reach v w ∧ S w) := by
  constructor
  · rintro ⟨w,path,inside⟩
    by_contra none
    have avoids : ∀ u, H.Reach v u → ¬ S u := by
      intro u reached member
      exact none ⟨u,reached,member⟩
    have reached := (reach_iff_of_avoiding H G S v avoids
      (fun u hu z => (localSteps u hu z).symm) w).mpr path
    exact avoids w reached inside
  · rintro ⟨w,path,inside⟩
    by_contra none
    have avoids : ∀ u, G.Reach v u → ¬ S u := by
      intro u reached member
      exact none ⟨u,reached,member⟩
    have reached := (reach_iff_of_avoiding G H S v avoids localSteps w).mpr path
    exact avoids w reached inside

/-- The equivalence is on complete boundary-free components. The only
excluded cases are precisely components touching the changed region. -/
def closedComponentEquiv
    (localSteps : ∀ u, ¬ S u → ∀ w, G.Step u w ↔ H.Step u w)
    (localBoundary : ∀ u, ¬ S u → (B u ↔ C u))
    (avoidsG : ∀ v, ClosedAt G B v → ∀ w, G.Reach v w → ¬ S w)
    (avoidsH : ∀ v, ClosedAt H C v → ∀ w, H.Reach v w → ¬ S w) :
    ClosedComponents G B ≃ ClosedComponents H C := by
  classical
  let root (q : ClosedComponents G B) : V := (Quotient.exists_rep q.val).choose
  have rooted (q : ClosedComponents G B) : Quotient.mk (componentSetoid G) (root q) = q.val :=
    (Quotient.exists_rep q.val).choose_spec
  have closed (q : ClosedComponents G B) : ClosedAt G B (root q) := by
    intro w path
    exact q.property w ((Quotient.sound path).symm.trans (rooted q))
  have transported (q : ClosedComponents G B) : ClosedAt H C (root q) :=
    closedAt_of_avoiding G H B C S (root q) (closed q) (avoidsG _ (closed q)) localSteps localBoundary
  let forward (q : ClosedComponents G B) : ClosedComponents H C :=
    ⟨Quotient.mk _ (root q),fun w equal => transported q w (Quotient.exact equal.symm)⟩
  have injective : Function.Injective forward := by
    intro q r equal
    have after : H.Reach (root q) (root r) := Quotient.exact (congrArg Subtype.val equal)
    have before := (reach_iff_of_avoiding G H S (root q) (avoidsG _ (closed q)) localSteps _).mpr after
    exact Subtype.ext ((rooted q).symm.trans ((Quotient.sound before).trans (rooted r)))
  have onto : Function.Surjective forward := by
    intro r
    obtain ⟨v,hv⟩ := Quotient.exists_rep r.val
    have hc : ClosedAt H C v := by
      intro w path
      exact r.property w ((Quotient.sound path).symm.trans hv)
    have original : ClosedAt G B v := closedAt_of_avoiding H G C B S v hc (avoidsH v hc)
      (fun u hu w => (localSteps u hu w).symm) (fun u hu => (localBoundary u hu).symm)
    let q : ClosedComponents G B :=
      ⟨Quotient.mk _ v,fun w equal => original w (Quotient.exact equal.symm)⟩
    have before : G.Reach (root q) v := Quotient.exact (rooted q)
    have after := (reach_iff_of_avoiding G H S (root q) (avoidsG _ (closed q)) localSteps v).mp before
    exact ⟨q,Subtype.ext ((Quotient.sound after).trans hv)⟩
  exact Equiv.ofBijective forward ⟨injective,onto⟩

theorem closed_count_eq
    (localSteps : ∀ u, ¬ S u → ∀ w, G.Step u w ↔ H.Step u w)
    (localBoundary : ∀ u, ¬ S u → (B u ↔ C u))
    (avoidsG : ∀ v, ClosedAt G B v → ∀ w, G.Reach v w → ¬ S w)
    (avoidsH : ∀ v, ClosedAt H C v → ∀ w, H.Reach v w → ¬ S w) :
    Nat.card (ClosedComponents G B) = Nat.card (ClosedComponents H C) :=
  Nat.card_congr (closedComponentEquiv G H B C S localSteps localBoundary avoidsG avoidsH)

end
end Mettapedia.GraphTheory.FourColor.ComponentSupportTransport
