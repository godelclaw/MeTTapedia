module

public import Mettapedia.GSLT.Core.RouteReplacement
public import Mettapedia.GSLT.Core.RouteViability
public import Mettapedia.GSLT.Core.Ultrainfinite

@[expose] public section

/-!
# Compatible witnesses along operational routes

A step may relate several source and target states, or none. Interpreting a
route retains every intermediate state and each local witness. Concatenation
is interpreted by the existing composition of proof-relevant relations.

A witness map between two routes extends through every serial context and
through composites of authored rewrite cells. No totality or path-lifting
assumption is imposed on the individual step relations.
-/

namespace Mettapedia.GSLT.RelationalRouteSemantics

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.LooseRelationEquipment

universe uObj uStep u uCell

namespace Semantics

noncomputable section

variable {Object : Type uObj} {Step : Object → Object → Type uStep}

/-- Local witness transports interpret all finite composites and serial
whiskerings of the authored rewrite cells. -/
def interpretCells (semantics : Semantics.{uObj, uStep, u} Step)
    {Generator : {a b : Object} → Route Step a b → Route Step a b → Type uCell}
    (onGenerator : ∀ {a b} {first second : Route Step a b},
      Generator first second → semantics.Replacement first second) :
    {a b : Object} → {first second : Route Step a b} →
      GeneratedTwoCell Generator first second → semantics.Replacement first second
  | _, _, _, _, .refl route => Cell.id (semantics.Witness route)
  | _, _, _, _, .generator cell => onGenerator cell
  | _, _, _, _, .vertical first second =>
      Cell.vcomp (semantics.interpretCells onGenerator first)
        (semantics.interpretCells onGenerator second)
  | _, _, _, _, .whiskerLeft initial cell =>
      semantics.replaceAfter initial (semantics.interpretCells onGenerator cell)
  | _, _, _, _, .whiskerRight suffix cell =>
      semantics.replaceBefore (semantics.interpretCells onGenerator cell) suffix

end
end Semantics
end Mettapedia.GSLT.RelationalRouteSemantics
