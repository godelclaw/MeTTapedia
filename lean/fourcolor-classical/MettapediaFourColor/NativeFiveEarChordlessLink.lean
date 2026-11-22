import MettapediaFourColor.SingleSixRimGeometry
import MettapediaFourColor.NativeFiveEarFanLink

/-!
# Geometry supplies the chordless link after five ear deletions

Ten distinct neighbours of degree five leave one possible rim exception
of degree six. The actual cyclic rotation chooses its position. The disk
geometry excludes every extra link edge, with no recursive colouring
or minimal counterexample assumption. The outer fan ports and their
admission remain further geometric obligations.
-/
namespace FourColor.NativeFiveEarChordlessLink

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeFiveEarFanGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (five : (threes R core).card = 5)
  (F : NativeEarBatch.Form R (threes R core))

include geometry remote remaining odd five in
theorem supplied : ∃ rotation : Data (rotationPrimalGraph F.map),
    ∃ d : (rotationPrimalGraph F.map).Dart,
      SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) rotation ∧
      d.fst = marker R core F ∧ (rotationPrimalGraph F.map).degree d.fst = 11 ∧
      ∃ start : Fin 11,
        (∀ a : Fin 10, degree F.map (PuncturedStarReturns.rim rotation d (n := 6)
          (start + ⟨a.val + 1,by omega⟩)) = 5) ∧
        ∀ i j : Fin 11, (rotationPrimalGraph F.map).Adj
          (PuncturedStarReturns.rim rotation d (n := 6) i)
          (PuncturedStarReturns.rim rotation d (n := 6) j) ↔ (cycleGraph 11).Adj i j := by
  let simple := NativeFiveEarFanGeometry.simple R core remaining F
  let G := rotationPrimalGraph F.map
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map simple v)
  obtain ⟨rotation,d,sphere,source,arityRaw,start,run⟩ :=
    NativeFiveEarFanLink.supplied R core geometry remote remaining odd five F
  have arity : G.degree d.fst = 11 :=
    (G.degree_instance_independent d.fst _ _).trans arityRaw
  have tri : ExceptionalOverlap.Triangular rotation := by
    intro x
    exact EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) x
  have profile : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6 := by
    intro v away
    rw [compare]
    apply NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F v
    exact fun same => away (same.trans source.symm)
  have low : ∀ v, 5 ≤ G.degree v := by
    intro v
    by_cases same : v = d.fst
    · rw [same,arity]
      omega
    · rcases profile v same with first | second <;> omega
  have ordinary (a : Fin 11) (away : a ≠ start) :
      G.degree (PuncturedStarReturns.rim rotation d (n := 6) a) = 5 := by
    let delta := a - start
    have nonzero : delta ≠ 0 := sub_ne_zero.mpr away
    have positive : 0 < delta.val := by
      by_contra small
      exact nonzero (Fin.ext (by simp only [Fin.val_zero]; omega))
    let j : Fin 10 := ⟨delta.val - 1,by have := delta.isLt; omega⟩
    have index : (⟨j.val + 1,by omega⟩ : Fin 11) = delta := Fin.ext (by dsimp [j]; omega)
    have value : start + (⟨j.val + 1,by omega⟩ : Fin 11) = a := by
      rw [index]
      dsimp only [delta]
      abel
    rw [compare]
    simpa only [value] using run j
  have tip : G.degree (PuncturedStarReturns.rim rotation d (n := 6) start) ≤ 6 := by
    have edge := EvenWheelBoundaryReading.petal_adjacent rotation d (n := 6) start
    have options := profile (PuncturedStarReturns.rim rotation d (n := 6) start) edge.ne.symm
    rcases options with first | second <;> omega
  refine ⟨rotation,d,sphere,source,arity,start,run,?_⟩
  exact SingleSixRimGeometry.supplied_at rotation d sphere.cyclic arity tri sphere low
    start ordinary tip

end
end FourColor.NativeFiveEarChordlessLink
