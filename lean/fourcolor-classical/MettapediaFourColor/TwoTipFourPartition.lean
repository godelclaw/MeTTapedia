import MettapediaFourColor.TwoTipFourPorts

/-!
# The actual hub, paired paths and full exterior partition the source

The evaluation is a genuine bijection onto all source vertices. The two
retained tips lie in the exterior; all eight active rim vertices and the
hub lie outside it. This partition uses actual cyclic geometry and keeps
every original exterior vertex, independently of any colouring.
-/
namespace FourColor.TwoTipFourPartition

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open TwoTipFourPorts (keep Exterior first second slot tip)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (k : ℕ) (bound : k ≤ 4)

local notation "R" => PuncturedStarReturns.rim rotation d (n := 5)

abbrev Vertex := TwoTipPairedFan.Vertex (Exterior rotation d k bound) k (4 - k)

def evaluate : Vertex rotation d k bound → V
  | .inl v => v.val
  | .inr none => d.fst
  | .inr (some p) => R (slot k bound p)

omit [Fintype V] in
theorem petal_not_kept (p : TwoTipFourPorts.Petals k) :
    R (slot k bound p) ∉ keep rotation d k bound := fun outside => outside.2 p rfl

variable (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 10)

include cyclic arity in
theorem evaluate_injective : Function.Injective (evaluate rotation d k bound) := by
  rintro (u | (_ | p)) (v | (_ | q)) same
  · exact congrArg Sum.inl (Subtype.ext same)
  · exact (u.property.1 same).elim
  · exact (u.property.2 q same).elim
  · exact (v.property.1 same.symm).elim
  · rfl
  · exact (EvenWheelBoundaryReading.petal_adjacent rotation d (slot k bound q)).ne same |>.elim
  · exact (v.property.2 p same.symm).elim
  · exact (EvenWheelBoundaryReading.petal_adjacent rotation d (slot k bound p)).ne.symm
      same |>.elim
  · apply congrArg (fun x => Sum.inr (some x))
    exact TwoTipFourIndices.slot_injective k bound
      (EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same)

omit [Fintype V] in
theorem evaluate_surjective : Function.Surjective (evaluate rotation d k bound) := by
  intro v
  by_cases outside : v ∈ keep rotation d k bound
  · exact ⟨.inl ⟨v,outside⟩,rfl⟩
  · by_cases hub : v = d.fst
    · exact ⟨.inr none,hub.symm⟩
    · have active : ∃ p : TwoTipFourPorts.Petals k, v = R (slot k bound p) := by
        by_contra absent
        apply outside
        refine ⟨hub,?_⟩
        intro p same
        exact absent ⟨p,same⟩
      obtain ⟨p,same⟩ := active
      exact ⟨.inr (some p),same.symm⟩

def equiv : Vertex rotation d k bound ≃ V :=
  Equiv.ofBijective (evaluate rotation d k bound)
    ⟨evaluate_injective rotation d k bound cyclic arity,
      evaluate_surjective rotation d k bound⟩

include cyclic arity in
theorem hub_exterior (v : Exterior rotation d k bound) : G.Adj d.fst v.val ↔
    v = first rotation d k bound cyclic arity ∨ v = second rotation d k bound cyclic arity := by
  constructor
  · intro edge
    obtain ⟨i,same⟩ := WheelNeighborhood.covers rotation d cyclic arity edge
    change R i = v.val at same
    by_cases atFirst : i = 0
    · exact Or.inl (Subtype.ext (same.symm.trans (congrArg R atFirst)))
    by_cases atSecond : i = tip k bound
    · exact Or.inr (Subtype.ext (same.symm.trans (congrArg R atSecond)))
    obtain ⟨p,index⟩ := TwoTipFourIndices.slot_covers k bound i atFirst atSecond
    exact (v.property.2 p (same.symm.trans (congrArg R index.symm))).elim
  · rintro (rfl | rfl)
    · exact EvenWheelBoundaryReading.petal_adjacent rotation d 0
    · exact EvenWheelBoundaryReading.petal_adjacent rotation d (tip k bound)

end
end FourColor.TwoTipFourPartition
