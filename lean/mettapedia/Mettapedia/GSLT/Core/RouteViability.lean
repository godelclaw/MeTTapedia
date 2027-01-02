module

public import Mettapedia.GSLT.Core.RouteWitness

@[expose] public section

/-! # Compatible terminal observations on finite routes -/

namespace Mettapedia.GSLT.RelationalRouteSemantics.Semantics

open Mettapedia.GSLT.Ultrainfinite

universe uObj uStep u

variable {Object : Type uObj} {Step : Object → Object → Type uStep}
variable (semantics : Semantics.{uObj, uStep, u} Step)

/-- A terminal observation restricts the compatible choices by the entire
remaining route, without requiring all possible states to extend. -/
def Viable {a b : Object} (route : Route Step a b)
    (terminal : semantics.State b → Prop) (x : semantics.State a) : Prop :=
  ∃ y, semantics.Supports route x y ∧ terminal y

/-- Backward viability composes exactly. This is a criterion, not an
assertion that the resulting viable set is nonempty. -/
theorem viable_append_iff {a b c : Object} (first : Route Step a b)
    (second : Route Step b c) (terminal : semantics.State c → Prop)
    (x : semantics.State a) :
    semantics.Viable (first.append second) terminal x ↔
      semantics.Viable first (semantics.Viable second terminal) x := by
  constructor
  · rintro ⟨z, supported, final⟩
    obtain ⟨y, left, right⟩ := (semantics.supports_append_iff first second x z).mp supported
    exact ⟨y, left, z, right, final⟩
  · rintro ⟨y, left, z, right, final⟩
    exact ⟨z, (semantics.supports_append_iff first second x z).mpr ⟨y, left, right⟩,
      final⟩

end Mettapedia.GSLT.RelationalRouteSemantics.Semantics
