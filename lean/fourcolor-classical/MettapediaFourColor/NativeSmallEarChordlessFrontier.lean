import MettapediaFourColor.NativeSmallEarTriangleContinuation
import MettapediaFourColor.CoreTenWheelChordContinuation
import MettapediaFourColor.NativeFanSaturatedFrontier
import MettapediaFourColor.NativeEarPairCyclicReading

/-!
# Every unresolved small-ear child has an actual chordless core link

Joint deletion supplies the simple spherical child, its complete source
profile and an actual cyclic core star. Every nonconsecutive chord is
consumed by the geometrically supplied triangle continuation. Otherwise
all remaining link edges are precisely between consecutive core neighbours.
The original parent retains complete compatible reconstruction.
-/
namespace FourColor.NativeSmallEarChordlessFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeFanSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (F : NativeEarBatch.Form R (threes R core))
  (smaller : NativeTwoSeamContinuation.Smaller R)

local notation "c" => NativeTightEarBatch.marker R core F

/-- The numbered rim and the actual connector pairs after simultaneous ear deletion. -/
def Ordered : Prop :=
    ∃ rotation : Data (rotationPrimalGraph F.map),
    ∃ d : (rotationPrimalGraph F.map).Dart,
      SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) rotation ∧
      d.fst = NativeTightEarBatch.marker R core F ∧
      (rotationPrimalGraph F.map).degree d.fst = (threes R core).card + 6 ∧
      (∀ i j : Fin ((threes R core).card + 6),
        (rotationPrimalGraph F.map).Adj (WheelNeighborhood.neighbor rotation d i)
          (WheelNeighborhood.neighbor rotation d j) → j = i - 1 ∨ j = i + 1) ∧
      ∀ e : {x : R.D // x ∈ marked R core},
        ∃ i j : Fin ((threes R core).card + 6),
          F.vertexMap (WheelNeighborhood.neighbor rotation d i) =
            NativeJointEarSupply.target R (connector R e.val false) ∧
          F.vertexMap (WheelNeighborhood.neighbor rotation d j) =
            NativeJointEarSupply.target R (connector R e.val true) ∧
          (j = i - 1 ∨ j = i + 1)

include geometry remote remaining odd smaller in
theorem supplied : (rotationPrimalGraph R).Colorable 4 ∨ Ordered R core F := by
  have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry odd.le remaining
  let faithful := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
  let G := rotationPrimalGraph F.map
  let rotation := NativeSimpleRealization.data F.map faithful
  have sphere := NativeSimpleRealization.sphere F.map faithful F.geometry
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map faithful v)
  obtain ⟨x,atCore⟩ := EulerianSphere.vertex_surjective F.map F.geometry c
  let d : G.Dart := NativeSimpleRealization.dartEquiv F.map faithful x
  have source : d.fst = c := atCore
  have arity : G.degree d.fst = (threes R core).card + 6 := by
    rw [source,compare]
    exact NativeEarTriangleContinuation.core_degree R core remote F cases.2.2.2
  have profile (v : F.Vertex) (away : v ≠ d.fst) : G.degree v = 5 ∨ G.degree v = 6 := by
    rw [compare]
    exact NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F v (fun same => away (same.trans source.symm))
  have minimum (v : F.Vertex) : 3 ≤ G.degree v := by
    by_cases same : v = d.fst
    · rw [same,arity]
      omega
    · rcases profile v same with five | six <;> omega
  have coreBound : G.degree d.fst ≤ 10 := by rw [arity]; omega
  have tri : ExceptionalOverlap.Triangular rotation := by
    intro a
    exact EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) a
  have size : Nat.card G.Dart ≤ Nat.card R.D := by
    have equal : Nat.card G.Dart = Nat.card F.map.D :=
      Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful).symm
    have count := F.dart_count
    simp only [← Nat.card_eq_fintype_card] at count
    omega
  rcases CoreTenWheelChordContinuation.colourable_or_chordless (n := (threes R core).card + 1)
      rotation sphere d arity tri minimum profile coreBound R size smaller with solved | pure
  · obtain ⟨full,_⟩ := F.reconstruct solved.some
    exact Or.inl ⟨full⟩
  · refine Or.inr ⟨rotation,d,sphere,source,arity,pure,?_⟩
    intro e
    obtain ⟨i,j,first,second,consecutive⟩ := NativeEarPairCyclicReading.paired_indices
      R core geometry remaining.toSimple F rotation d sphere.cyclic arity source pure e
    refine ⟨i,j,?_,?_,consecutive⟩
    · rw [first,NativeFiveEarFanGeometry.lifted_value]
      rfl
    · rw [second,NativeFiveEarFanGeometry.lifted_value]
      rfl

end
end FourColor.NativeSmallEarChordlessFrontier
