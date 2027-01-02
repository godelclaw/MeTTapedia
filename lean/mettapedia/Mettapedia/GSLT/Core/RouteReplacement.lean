module

public import Mettapedia.GSLT.Core.RouteWitness

@[expose] public section

/-!
# Transport along finite routes

A replacement carries the entire witness between fixed endpoints.
It can be applied before and after arbitrary compatible routes.
-/

namespace Mettapedia.GSLT.RelationalRouteSemantics

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.LooseRelationEquipment

universe uObj uStep u

namespace Semantics

noncomputable section

variable {Object : Type uObj} {Step : Object → Object → Type uStep}
variable (semantics : Semantics.{uObj, uStep, u} Step)

/-- A route replacement which preserves its exterior states and transports
actual witnesses. The direction of this map matters for reconstruction. -/
abbrev Replacement {a b : Object} (first second : Route Step a b) :=
  Cell id id (semantics.Witness first) (semantics.Witness second)

def replaceAfter {a b c : Object} (initial : Route Step a b)
    {first second : Route Step b c} (replacement : semantics.Replacement first second) :
    semantics.Replacement (initial.append first) (initial.append second) where
  map := fun {x z} witness =>
    (semantics.appendEquiv initial second x z).symm
      ((Cell.hcomp (Cell.id (semantics.Witness initial)) replacement).map
        (semantics.appendEquiv initial first x z witness))

def replaceBefore {a b c : Object} {first second : Route Step a b}
    (replacement : semantics.Replacement first second) (suffix : Route Step b c) :
    semantics.Replacement (first.append suffix) (second.append suffix) where
  map := fun {x z} witness =>
    (semantics.appendEquiv second suffix x z).symm
      ((Cell.hcomp replacement (Cell.id (semantics.Witness suffix))).map
        (semantics.appendEquiv first suffix x z witness))

/-- Replacing a middle route is sound in every well-typed serial context. -/
def replaceInContext {a b c d : Object} (initial : Route Step a b)
    {first second : Route Step b c} (replacement : semantics.Replacement first second)
    (suffix : Route Step c d) :
    semantics.Replacement ((initial.append first).append suffix)
      ((initial.append second).append suffix) :=
  semantics.replaceBefore (semantics.replaceAfter initial replacement) suffix

theorem supports_of_replacement {a b : Object} {first second : Route Step a b}
    (replacement : semantics.Replacement first second)
    {x : semantics.State a} {y : semantics.State b}
    (supported : semantics.Supports first x y) : semantics.Supports second x y := by
  obtain ⟨witness⟩ := supported
  exact ⟨replacement.map witness⟩

end
end Semantics
end Mettapedia.GSLT.RelationalRouteSemantics
