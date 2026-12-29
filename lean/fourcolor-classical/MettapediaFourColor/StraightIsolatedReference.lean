import MettapediaFourColor.StraightIsolatedGain
import MettapediaFourColor.LocalPortBridgeNative
import MettapediaFourColor.LocalReference
import MettapediaFourColor.ReferenceWheelReading

/-!
# The contact forced in an actual minimal map
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround


open GoertzelV24SimpleGraphTaitBridge ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) := Fintype.ofFinite _

/-- In a reference minimal counterexample the last exceptional disk
is supplied with its contraction colouring by planar minimality. -/
theorem five_contacts : Toll.Contacts (dualGraph A small pt) := by
  let D := original A small pt
  let sm := native A small pt
  let sph := sm.toBridgelessSphericalCubicMapData
  have g := geometry_of_minimal D sm
  have six := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample D sm
  have all := fun i j (e : _ ) => single_of_minimal D sm (x := i) (y := j) e
  have erase := erase_single D sph g all
  exact forced_contacts D sph g six erase (fun _ _ => Port.Wheel.no_bridge A small pt)
    (graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm)

theorem adjacent_fives : ¬Relay.Separate (dualGraph A small pt) :=
  (five_contacts A small pt).touch

/-- The measured contacts count *original oriented darts*. A reversed
dart has its own entry. -/
def doubleDarts {D : Type} [Fintype D] (M : Hypermap D) : Finset D :=
  Finset.univ.filter fun d => M.arity d = 5 ∧ M.arity (M.edge d) = 5

theorem partner_count : (doubleDarts A).card = Relay.partners (dualGraph A small pt) := by
  let G := dualGraph A small pt
  let e := ReferenceWheelReading.darts A small pt
  have lab (i : B) : G.degree (e i).fst = A.arity i ∧
      G.degree (e i).snd = A.arity (A.edge i) := by
    refine ⟨ReferenceWheelReading.degree A small pt i,?_⟩
    have d := ReferenceWheelReading.degree A small pt (A.edge i)
    rw [ReferenceWheelReading.flip] at d
    exact d
  unfold Relay.partners
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun i _ => ⟨(e i).fst,(e i).snd⟩) ?_ ?_ ?_
  · intro i h
    obtain ⟨f,g⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lab i).1.trans f⟩,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e i).adj,(lab i).2.trans g⟩⟩
  · intro i _ j _ eq
    apply e.injective
    have u : (e i).fst = (e j).fst := congrArg Sigma.fst eq
    have v : (e i).snd = (e j).snd :=
      congrArg (fun q : Σ _ : Face (original A small pt), Face (original A small pt) => q.2) eq
    exact SimpleGraph.Dart.ext _ _ (Prod.ext u v)
  rintro ⟨p,q⟩ h
  obtain ⟨a,b⟩ := Finset.mem_sigma.mp h
  obtain ⟨m,f⟩ := Finset.mem_filter.mp b
  let z : G.Dart := ⟨(p,q),(G.mem_neighborFinset _ _).mp m⟩
  obtain ⟨i,hi⟩ := e.surjective z
  have t := lab i
  rw [hi] at t
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    t.1.symm.trans (Finset.mem_filter.mp a).2,t.2.symm.trans f⟩,by rw [hi]⟩

omit [DecidableEq B] in
include small in
theorem twenty_four [Nonempty B] : 24 ≤ (doubleDarts A).card := by
  classical
  let b := Classical.choice (inferInstance : Nonempty B)
  rw [partner_count A small b]
  exact (five_contacts A small b).darts

theorem adjacent_arities {B : Type} [Finite B] [Nonempty B] (A : Hypermap B)
    (small : A.MinimalCounterExample) : ∃ d, A.arity d = 5 ∧ A.arity (A.edge d) = 5 := by
  let := Fintype.ofFinite B
  obtain ⟨d,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 24) (twenty_four A small))
  exact ⟨d,(Finset.mem_filter.mp h).2⟩

/-- Same premise as the adjacent-pentagon law. The proof uses
no catalogue reducibility certificates or presentation scripts.
It still uses finite checks on the smaller family of disks. -/
theorem fourColor_of_isolated_sites
    (law : ∀ {D : Type} [Finite D] (M : Hypermap D), M.MinimalCounterExample →
      ∀ d : D, M.arity d = 5 → M.arity (M.edge d) ≠ 5) : FourColorTheorem := by
  apply fourColorTheorem_of_unavoidability
  intro D _ M sm
  cases isEmpty_or_nonempty D with
  | inl empty =>
    exact sm.noncolorable ⟨fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨d,a,b⟩ := adjacent_arities M sm
    exact law M sm d a b

end
end Sphere
end FourColor.Augment.Local.Straight
