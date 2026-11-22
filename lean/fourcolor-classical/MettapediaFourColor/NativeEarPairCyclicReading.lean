import MettapediaFourColor.NativeFiveEarFanGeometry
import MettapediaFourColor.EvenWheelBoundaryReading

/-!
# Each deleted ear supplies an actual consecutive pair in a chordless link

The two surviving connectors of a degree-three ear are adjacent in the
source and in the joint deletion. Recognition in the child's actual
cyclic link therefore makes them consecutive whenever that link has no
chords. No preservation of a chosen index order through deletion is assumed.
-/
namespace FourColor.NativeEarPairCyclicReading

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface NativeFiveEarFanGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)

include geometry in
theorem connector_pair (d : R.D) (member : d ∈ marked R core) :
    (rotationPrimalGraph R).Adj (target R (connector R d false))
      (target R (connector R d true)) := by
  let a := R.alpha d
  have three : degree R (R.vertOf a) = 3 := (marked_data R core d member).2
  have one : NativeThreeStar.neighbour R a 1 = target R (connector R d false) := by
    have turn := NativeJointEarGeometry.face_turn R geometry (R.rho.symm d)
    simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,NativeThreeStar.spoke,
      Fin.val_one,pow_one,a,connector,Bool.false_eq_true,ite_false,R.rho.apply_symm_apply,target]
      using turn
  have two : NativeThreeStar.neighbour R a 2 = target R (connector R d true) := by
    have turn := NativeThreeStar.rim_target R a geometry three 0
    have index : (0 : Fin 3) - 1 = 2 := by decide
    rw [index] at turn
    simpa only [NativeThreeStar.rim,NativeThreeStar.reverse,NativeThreeStar.spoke,
      Fin.val_zero,pow_zero,Equiv.Perm.one_apply,a,R.alpha_involutive,connector,ite_true,target]
      using turn.symm
  rw [← one,← two]
  exact NativeThreeStar.neighbour_adj R a geometry three 1 2 (by decide)

variable (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (F : NativeEarBatch.Form R (threes R core))

include geometry remaining in
theorem lifted_pair (e : {d : R.D // d ∈ marked R core}) :
    (rotationPrimalGraph F.map).Adj (lifted R core geometry remaining F (e,false))
      (lifted R core geometry remaining F (e,true)) := by
  apply (F.adjacency _ _).mpr
  rw [lifted_value,lifted_value]
  exact connector_pair R core geometry e.val e.property

variable (rotation : Data (rotationPrimalGraph F.map))
  (d : (rotationPrimalGraph F.map).Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic)
  (arity : (rotationPrimalGraph F.map).degree d.fst = n + 5)
  (atCore : d.fst = marker R core F)
  (chordless : ∀ i j : Fin (n + 5),
    (rotationPrimalGraph F.map).Adj (WheelNeighborhood.neighbor rotation d i)
      (WheelNeighborhood.neighbor rotation d j) → j = i - 1 ∨ j = i + 1)

include geometry remaining cyclic arity atCore chordless in
theorem paired_indices (e : {d : R.D // d ∈ marked R core}) :
    ∃ i j : Fin (n + 5),
      WheelNeighborhood.neighbor rotation d i = lifted R core geometry remaining F (e,false) ∧
      WheelNeighborhood.neighbor rotation d j = lifted R core geometry remaining F (e,true) ∧
      (j = i - 1 ∨ j = i + 1) := by
  have near (side : Bool) : (rotationPrimalGraph F.map).Adj d.fst
      (lifted R core geometry remaining F (e,side)) := by
    rw [atCore]
    exact lifted_adjacent R core geometry remaining F (e,side)
  obtain ⟨i,first⟩ := WheelNeighborhood.covers rotation d cyclic arity (near false)
  obtain ⟨j,second⟩ := WheelNeighborhood.covers rotation d cyclic arity (near true)
  have edge := lifted_pair R core geometry remaining F e
  rw [← first,← second] at edge
  exact ⟨i,j,first,second,chordless i j edge⟩

end
end FourColor.NativeEarPairCyclicReading
