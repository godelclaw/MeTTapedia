import MettapediaFourColor.FiveRimAnnulus

/-!
# Recentring an actual hub star retains its outer annular observation

The root at position i has the old rim vertices i and i+1 at its first
two positions. Its facial base is therefore literally the old base at i,
and its outer boundary vertex zero is the original boundary vertex i.
-/
namespace FourColor.FiveRimAnnulusRecenter

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open PuncturedStarReturns (rim)
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)

def root (i : Index n) : G.Dart := WheelNeighborhood.around rotation d i.val

omit [Fintype V] in
theorem at_hub (i : Index n) : (root rotation d i).fst = d.fst :=
  WheelNeighborhood.around_fst rotation d i.val

include arity in
theorem root_arity (i : Index n) : G.degree (root rotation d i).fst = n + 5 := by
  rw [at_hub]
  exact arity

omit [Fintype V] in
theorem zero (i : Index n) : rim rotation (root rotation d i) (0 : Index n) =
    rim rotation d i := rfl

include cyclic arity in
theorem one (i : Index n) : rim rotation (root rotation d i) (1 : Index n) =
    rim rotation d (i + 1) := by
  have next := WheelNeighborhood.around_next rotation d cyclic arity (by omega) i
  have index : WheelNeighborhood.next (by omega : 0 < n + 5) i = i + 1 := by
    apply Fin.ext
    simp only [WheelNeighborhood.next,Fin.val_add,Fin.val_one]
  simpa only [rim,EvenWheelBoundaryReading.petal,WheelNeighborhood.neighbor,
    WheelNeighborhood.around,Fin.val_one,pow_one,index,root] using
      congrArg (fun a : G.Dart => a.snd) next

include cyclic arity tri in
theorem base_zero (i : Index n) :
    FiveRimAnnulus.base rotation (root rotation d i) cyclic
      (root_arity rotation d arity i) tri (0 : Index n) =
        FiveRimAnnulus.base rotation d cyclic arity tri i := by
  apply Dart.ext
  apply Prod.ext
  · exact zero rotation d i
  · exact one rotation d cyclic arity i

include cyclic arity tri in
theorem boundary_zero (i : Index n) :
    FiveRimAnnulus.boundary rotation (root rotation d i) cyclic
      (root_arity rotation d arity i) tri (0 : Index n) =
        FiveRimAnnulus.boundary rotation d cyclic arity tri i := by
  change ((rotation.vertexRotation ^ 4)
    (FiveRimAnnulus.base rotation (root rotation d i) cyclic
      (root_arity rotation d arity i) tri 0)).snd = _
  rw [base_zero]
  rfl

end
end FourColor.FiveRimAnnulusRecenter
