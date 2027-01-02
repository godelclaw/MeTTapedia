module

public import Mathlib.Logic.Equiv.Prod
public import Mettapedia.GSLT.Core.LooseRelationEquipment

@[expose] public section

/-!
# Finite routes with compatible witnesses

A route records every step. Splitting its interpretation at a join
retains a single state at that join and both witnessing histories.
-/

namespace Mettapedia.GSLT.Ultrainfinite

universe uObj uStep uObservation

/-- A route retains its authored one-steps instead of collapsing them to a
composite or an endpoint relation. -/
inductive Route {Object : Type uObj}
    (Step : Object → Object → Type uStep) : Object → Object → Type _ where
  | refl (object : Object) : Route Step object object
  | cons {source middle target : Object} :
      Step source middle → Route Step middle target → Route Step source target

namespace Route

def append {Object : Type uObj} {Step : Object → Object → Type uStep}
    {source middle target : Object}
    (first : Route Step source middle) (second : Route Step middle target) :
    Route Step source target :=
  match first with
  | .refl _ => second
  | .cons step rest => .cons step (append rest second)

def length {Object : Type uObj} {Step : Object → Object → Type uStep}
    {source target : Object} : Route Step source target → Nat
  | .refl _ => 0
  | .cons _ rest => rest.length + 1

@[simp] theorem refl_append
    {Object : Type uObj} {Step : Object → Object → Type uStep}
    {source target : Object} (route : Route Step source target) :
    append (.refl source) route = route := rfl

@[simp] theorem append_refl
    {Object : Type uObj} {Step : Object → Object → Type uStep}
    {source target : Object} (route : Route Step source target) :
    append route (.refl target) = route := by
  induction route with
  | refl => rfl
  | cons step rest inductionHypothesis =>
      simp [append, inductionHypothesis]

theorem append_assoc
    {Object : Type uObj} {Step : Object → Object → Type uStep}
    {a b c d : Object}
    (first : Route Step a b) (second : Route Step b c)
    (third : Route Step c d) :
    append (append first second) third =
      append first (append second third) := by
  induction first with
  | refl => rfl
  | cons step rest inductionHypothesis =>
      simp [append, inductionHypothesis]

@[simp] theorem length_append
    {Object : Type uObj} {Step : Object → Object → Type uStep}
    {source middle target : Object}
    (first : Route Step source middle) (second : Route Step middle target) :
    (append first second).length = first.length + second.length := by
  induction first with
  | refl => simp [append, length]
  | cons step rest inductionHypothesis =>
      simp [append, length, inductionHypothesis, Nat.add_assoc,
        Nat.add_comm]

/-- A step-invariant observation is invariant along every proof-relevant
route.  This is the reusable conservation law behind staged routes: retaining
the individual steps changes the available evidence, not the observation. -/
theorem observe_eq_of_route
    {Object : Type uObj} {Step : Object → Object → Type uStep}
    {Observation : Type uObservation}
    (observe : Object → Observation)
    (stepInvariant : ∀ {source target}, Step source target →
      observe source = observe target)
    {source target : Object} (route : Route Step source target) :
    observe source = observe target := by
  induction route with
  | refl => rfl
  | cons step rest inductionHypothesis =>
      exact (stepInvariant step).trans inductionHypothesis

end Route

end Mettapedia.GSLT.Ultrainfinite

namespace Mettapedia.GSLT.RelationalRouteSemantics

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.LooseRelationEquipment

universe uObj uStep u

/-- States at interfaces and a witness relation for each authored step. -/
structure Semantics {Object : Type uObj} (Step : Object → Object → Type uStep) where
  State : Object → Type u
  step : {source target : Object} → Step source target →
    Loose (State source) (State target)

namespace Semantics

noncomputable section

variable {Object : Type uObj} {Step : Object → Object → Type uStep}
variable (semantics : Semantics.{uObj, uStep, u} Step)

/-- All the compatible choices along a specified route, retained as data. -/
def Witness (semantics : Semantics.{uObj, uStep, u} Step) : {source target : Object} → Route Step source target →
    Loose (semantics.State source) (semantics.State target)
  | _, _, .refl _ => identity
  | _, _, .cons event rest => comp (semantics.step event) (semantics.Witness rest)

/-- Splitting a route at a chosen interface gives exactly one intermediate
state and a witness for each side. This equivalence retains multiplicities. -/
def appendEquiv {a b c : Object} (first : Route Step a b)
    (second : Route Step b c) (x : semantics.State a) (z : semantics.State c) :
    semantics.Witness (first.append second) x z ≃
      comp (semantics.Witness first) (semantics.Witness second) x z := by
  induction first with
  | refl => exact (compIdentityLeft (semantics.Witness second) x z).symm
  | @cons a middle b event rest ih =>
      exact (Equiv.sigmaCongrRight fun y =>
        Equiv.prodCongr (Equiv.refl _) (ih second y)).trans
        (compAssoc (semantics.step event) (semantics.Witness rest)
          (semantics.Witness second) x z).symm

/-- The support of the witness relation forgets witnesses only at the end. -/
def Supports {a b : Object} (route : Route Step a b)
    (x : semantics.State a) (y : semantics.State b) : Prop :=
  Nonempty (semantics.Witness route x y)

theorem supports_append_iff {a b c : Object} (first : Route Step a b)
    (second : Route Step b c) (x : semantics.State a) (z : semantics.State c) :
    semantics.Supports (first.append second) x z ↔
      ∃ y, semantics.Supports first x y ∧ semantics.Supports second y z := by
  constructor
  · rintro ⟨witness⟩
    obtain ⟨y, left, right⟩ := semantics.appendEquiv first second x z witness
    exact ⟨y, ⟨left⟩, ⟨right⟩⟩
  · rintro ⟨y, ⟨left⟩, ⟨right⟩⟩
    exact ⟨(semantics.appendEquiv first second x z).symm ⟨y, left, right⟩⟩

end
end Semantics
end Mettapedia.GSLT.RelationalRouteSemantics
