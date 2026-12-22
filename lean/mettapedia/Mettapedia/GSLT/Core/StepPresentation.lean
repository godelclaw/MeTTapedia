import Mettapedia.GSLT.Core.LooseRelationEquipment

/-! # Witnesses for individual graph-structured lambda theory steps -/

namespace Mettapedia.GSLT.ProofRelevantPresentation

open Mettapedia.GSLT.LooseRelationEquipment

universe u

/-- An authored, proof-relevant presentation of every one-step reduction in a
semantic GSLT.  `erases_iff` prevents both missing authored events and events
that invent a semantic step. -/
structure StepPresentation (theory : GSLT.{u}) where
  Evidence : Loose theory.Term theory.Term
  erases_iff : forall source target,
    Nonempty (Evidence source target) ↔ theory.Step source target

namespace StepPresentation

variable {theory : GSLT.{u}}

/-- Erase one authored event to the proposition-valued GSLT step. -/
theorem erase (presentation : StepPresentation theory)
    {source target : theory.Term}
    (evidence : presentation.Evidence source target) :
    theory.Step source target :=
  (presentation.erases_iff source target).mp ⟨evidence⟩

/-- Every semantic GSLT step has at least one authored event. -/
theorem present (presentation : StepPresentation theory)
    {source target : theory.Term} (step : theory.Step source target) :
    Nonempty (presentation.Evidence source target) :=
  (presentation.erases_iff source target).mpr step

end StepPresentation

end Mettapedia.GSLT.ProofRelevantPresentation
