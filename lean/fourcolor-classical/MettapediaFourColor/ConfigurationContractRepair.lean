import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.BoundaryTriangleContractRepair

/-!
# Contraction assignments in exact graph presentations

An edge predicate represents the reference contract only after every dart's
membership in the edge closure has been checked. The equivalence below then
retains the complete assignment and ordered boundary trace in both directions.
-/

namespace FourColor.ConfigurationContractRepair

open BoundaryTriangleContractRepair

variable {D V : Type*} {M : Hypermap D} {G : SimpleGraph V}
    (P : ConfigurationFaceGraph.Presentation M G) (marked : V → V → Prop)
    (cc : List D)
    (marks : ∀ d, marked (P.vertex d) (P.vertex (M.edge d)) ↔ d ∈ M.insertE cc)

def assignmentEquiv : Assignment G marked ≃ P.ContractAssignment cc where
  toFun k := ⟨k.val, by
    intro d
    have h := k.property _ _ ((P.adjacent _ _).mpr ⟨d,rfl,rfl⟩)
    constructor
    · intro eq; exact (marks d).mp (h.mp eq.symm)
    · intro mem; exact (h.mpr ((marks d).mpr mem)).symm⟩
  invFun k := ⟨k.val, by
    intro x y edge
    obtain ⟨d,rfl,rfl⟩ := (P.adjacent _ _).mp edge
    constructor
    · intro eq; exact (marks d).mpr ((k.property d).mp eq.symm)
    · intro mem; exact ((k.property d).mpr ((marks d).mp mem)).symm⟩
  left_inv k := rfl
  right_inv k := rfl

include marks in
theorem trace_iff (r : List D) (et : List Color) :
    ContractTrace G marked (r.map P.vertex) et ↔ M.CcRingTrace cc r et := by
  rw [P.ccRingTrace_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨assignmentEquiv P marked cc marks k,?_⟩
    change et = trace (r.map (fun d => k.val (P.vertex d)))
    simpa only [List.map_map, Function.comp_def] using hk
  · rintro ⟨k,hk⟩
    refine ⟨(assignmentEquiv P marked cc marks).symm k,?_⟩
    change et = trace ((r.map P.vertex).map k.val)
    simpa only [List.map_map, Function.comp_def] using hk

end FourColor.ConfigurationContractRepair
