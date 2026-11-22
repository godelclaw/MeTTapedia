import MettapediaFourColor.NativeFiveEarRetainedHatContinuation
import MettapediaFourColor.SixTipFanContinuation
import MettapediaFourColor.WheelRimShift

/-!
# Five isolated native ears have a geometrically supplied fan continuation

If all eleven retained core neighbours have degree five, the retained-hat
repair applies. Otherwise the actual six-valent neighbour fixes the cyclic
start, and the all-hat six-tip repair applies. Both yield strictly smaller
admitted native maps and reconstruct the whole parent from complete child
colourings. The full native induction hypothesis remains explicit.
-/
namespace FourColor.NativeFiveEarFanContinuation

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
  (smaller : NativeTwoSeamContinuation.Smaller R)

include geometry remote remaining odd five F smaller in
theorem colourable : (rotationPrimalGraph R).Colorable 4 := by
  rcases NativeFiveEarRetainedHatContinuation.colourable_or_six
      R core geometry remote remaining odd five F smaller with solved | pending
  · exact solved
  obtain ⟨v,edge,atSix⟩ := pending
  let simple := NativeFiveEarFanGeometry.simple R core remaining F
  let G := rotationPrimalGraph F.map
  have compare (w : F.Vertex) : G.degree w = degree F.map w :=
    (G.degree_instance_independent w _ _).trans (NativeSimpleRealization.degree F.map simple w)
  obtain ⟨rotation,d,sphere,source,arityRaw,start,run⟩ :=
    NativeFiveEarFanLink.supplied R core geometry remote remaining odd five F
  have arity : G.degree d.fst = 11 :=
    (G.degree_instance_independent d.fst _ _).trans arityRaw
  let shifted := WheelNeighborhood.around rotation d start.val
  have shifted_source : shifted.fst = marker R core F :=
    (WheelNeighborhood.around_fst rotation d start.val).trans source
  have shifted_arity : G.degree shifted.fst = 11 := by
    rw [WheelNeighborhood.around_fst]
    exact arity
  have tri : ExceptionalOverlap.Triangular rotation := by
    intro x
    exact EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) x
  have ordinary (i : Fin 11) (away : i ≠ 0) :
      G.degree (PuncturedStarReturns.rim rotation shifted (n := 6) i) = 5 := by
    have positive : 0 < i.val := by
      by_contra small
      exact away (Fin.ext (by simp only [Fin.val_zero]; omega))
    let j : Fin 10 := ⟨i.val - 1,by have := i.isLt; omega⟩
    have index : (⟨j.val + 1,by omega⟩ : Fin 11) = i := Fin.ext (by dsimp [j]; omega)
    have shift := WheelRimShift.rim rotation d sphere.cyclic arity start i
    change G.degree (EvenWheelBoundaryReading.petal rotation shifted i) = 5
    rw [shift,compare]
    simpa only [index] using run j
  have tip : G.degree (PuncturedStarReturns.rim rotation shifted (n := 6) 0) = 6 := by
    have near : G.Adj shifted.fst v := by simpa only [shifted_source] using edge
    obtain ⟨i,value⟩ := WheelNeighborhood.covers rotation shifted sphere.cyclic shifted_arity near
    have six : G.degree v = 6 := (compare v).trans atSix
    by_cases atZero : i = 0
    · subst i
      change G.degree (WheelNeighborhood.neighbor rotation shifted 0) = 6
      rw [value]
      exact six
    · have first := ordinary i atZero
      change G.degree (WheelNeighborhood.neighbor rotation shifted i) = 5 at first
      rw [value,six] at first
      omega
  have profile : ∀ w, w ≠ shifted.fst → G.degree w = 5 ∨ G.degree w = 6 := by
    intro w away
    rw [compare]
    apply NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F w
    exact fun same => away (same.trans shifted_source.symm)
  have low : ∀ w, 5 ≤ G.degree w := by
    intro w
    by_cases same : w = shifted.fst
    · rw [same,shifted_arity]
      omega
    · rcases profile w same with first | second <;> omega
  have size : Nat.card G.Dart ≤ Nat.card R.D := by
    have equal := Nat.card_congr (NativeSimpleRealization.dartEquiv F.map simple).symm
    have strict := NativeEarBatch.strict R (threes R core) F
      (Finset.card_pos.mp (by omega : 0 < (threes R core).card))
    exact equal.le.trans strict.le
  have child := SixTipFanContinuation.colourable rotation shifted sphere.cyclic shifted_arity tri
    ordinary tip sphere low profile R size smaller
  obtain ⟨full,_⟩ := F.reconstruct child.some
  exact ⟨full⟩

end
end FourColor.NativeFiveEarFanContinuation
