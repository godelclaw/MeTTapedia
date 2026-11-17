import MettapediaFourColor.NativeOctavalentFivePurity
import MettapediaFourColor.NativeMinimumFiveFilling

/-!
# Induced five-cycles through the exceptional core have actual fillings

The original induced cycle supplies a matching exact dual five-cut. Both
shores have at least five vertices. If both were nonterminal, the cut
could not touch the exceptional dual face, while the source cycle at the
core forces precisely that incidence. A terminal five-vertex shore then
supplies the actual degree-five vertex adjacent to the whole source cycle.
-/
namespace FourColor.NativeOctavalentLocalFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryRegionBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RotationVertexCutProfile
open NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (core : V)
  (eight : G.degree core = 8)
  (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
  (neighbours : ∀ v, G.Adj core v → G.degree v = 5)

local notation "low" => NativeOctavalentExactBudget.minimum core eight degrees
local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (low)
local notation "S" => Data.toRotationSystem (graph rotation sphere)
  (data rotation sphere (NativeOctavalentExactBudget.minimum core eight degrees))
local notation "L" => NativeDualFaceVertices.faces rotation sphere (low)
local notation "P" => primalDartEquiv (native rotation sphere) (simple rotation sphere (low))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere eight degrees neighbours in
theorem supplied (C : cycleGraph 5 ↪g G) (through : ∃ i, C i = core) :
    ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i) := by
  have cyclic := NativeOctavalentCutBalance.cyclic_five
    rotation sphere core eight degrees neighbours
  have minimum (v : V) : 5 ≤ G.degree v := by
    by_cases same : v = core
    · rw [same,eight]
      decide
    · rcases degrees v same with five | six <;> omega
  obtain ⟨cut,separates,left,right,_,_⟩ :=
    NativeInducedFiveCut.exists_cyclic_cut_of_cyclic_five rotation sphere (low) cyclic C
  by_cases small : Nat.card {f // cut.side f} = 5
  · exact NativeMinimumFiveFilling.filling_of_shore rotation sphere minimum cyclic C cut small
      separates
  by_cases small : Nat.card {f // ¬ cut.side f} = 5
  · apply NativeMinimumFiveFilling.filling_of_shore rotation sphere minimum cyclic C cut.compl small
    intro d
    change _ ↔ (¬ cut.side _ ∧ ¬¬ cut.side _) ∨ (¬ cut.side _ ∧ ¬¬ cut.side _)
    rw [separates]
    tauto
  have large : 6 ≤ Nat.card {f // cut.side f} := by omega
  have opposite : 6 ≤ Nat.card {f // ¬ cut.side f} := by omega
  apply (NativeOctavalentFivePurity.core_not_touched rotation sphere core eight degrees neighbours
    cut large opposite).elim
  obtain ⟨i,atCore⟩ := through
  let q := NativeInducedFiveCut.step C i
  let d := P q
  apply (mem_cutSideTransitionFaces_iff (S) _ _).mpr
  refine ⟨d,(mem_orbitFaceSideTransitionDarts_iff (S) _ _ d).mpr ⟨?_,?_⟩⟩
  · apply (L).injective
    rw [NativeDualFaceVertices.value,(L).apply_symm_apply]
    change ((P).symm (P q)).fst = core
    rw [Equiv.symm_apply_apply]
    exact atCore
  · have kept : deletedRegionKeep (exactCutVertexSide cut) = (fun f => ¬ cut.side f) := by
      funext f
      apply propext
      simp [deletedRegionKeep]
    rw [kept,(S).vert_phi_eq_vert_alpha]
    have crossing := (separates q).mp (NativeInducedFiveCut.step_mem C i)
    change (¬ cut.side (dartOrbitFace R q)) ≠ (¬ cut.side (dartOrbitFace R q.symm))
    tauto

end
end FourColor.NativeOctavalentLocalFilling
