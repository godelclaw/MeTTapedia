import MettapediaFourColor.NativeNormalizedLabels
import MettapediaFourColor.CoreWheelLowNormalization
import MettapediaFourColor.NativeCoreCurvature

/-!
# Native wheel normalization preserves the remote curvature budget

The actual vertex-orbit labels form an equivalence with the exact simple
quotient. Simple degree bounds native degree below; the injective original
dart projection bounds each noncore native degree above. Away from the core
these bounds agree with the unchanged original degree. This transports the
minimum-five condition and the original twelve-defect budget to the native
rotation without suppressing its parallel edges.
-/
namespace FourColor.NativeWheelCurvature

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation geometry.triangular q

variable (F : CoreWheelNormalization.Form rotation geometry d degree profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
local notation "R" => NativeTriangularRealization.rotation F outer

include sphere in
theorem faithful : ∀ a b, (H).CNode a b ↔ q a.val.fst = q b.val.fst :=
  (JointWheelCarrierPlanar.planar_and_faithful rotation geometry.triangular sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)).2

def labels : Orbit F.map.node ≃ CoreWheelRemote.Vertex P :=
  NativeNormalizedLabels.vertices F (faithful rotation geometry d degree profile even sphere)

theorem label_value (point : F.Dart) :
    labels rotation geometry d degree profile even F sphere ((R).vertOf point) =
      q (F.projection point).val.fst := rfl

include sphere in
theorem projected_upper (point : F.Dart) (u : V)
    (at_u : q (F.projection point).val.fst = q u) (away : q u ≠ q (P).hub) :
    EulerianSphere.degree R ((R).vertOf point) ≤ G.degree u := by
  let projection (e : F.Dart) : G.Dart := (F.projection e).val
  apply NativeProjectionDegree.degree_le G R point u projection
  · intro x y same
    exact F.injective (Subtype.ext same)
  · intro e same
    have related := (NativeTriangularRealization.node_projection F outer e point).mp same
    have same_label := ((faithful rotation geometry d degree profile even sphere _ _).mp
      related).trans at_u
    exact (CoreRemoteQuotient.singleton q (P).hub (CoreWheelRemote.single_core P)
      away same_label.symm).symm

theorem simple_lower (v : Orbit F.map.node) :
    (CoreWheelRemote.graph P).degree (labels rotation geometry d degree profile even F sphere v) ≤
      EulerianSphere.degree R v := by
  have equality := (NativeNormalizedLabels.graphIso F
    (faithful rotation geometry d degree profile even sphere) outer).degree_eq v
  exact equality.trans_le (NativeCoreCurvature.neighbours_le_degree R v)

theorem upper (core : Orbit F.map.node)
    (at_core : labels rotation geometry d degree profile even F sphere core = q (P).hub)
    (old : ∀ v, G.degree v ≤ 6) :
    ∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6 := by
  intro v away
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have different : q (F.projection point).val.fst ≠ q (P).hub := by
    intro same
    apply away
    apply (labels rotation geometry d degree profile even F sphere).injective
    exact (label_value rotation geometry d degree profile even F outer sphere point).trans
      (same.trans at_core.symm)
  exact (projected_upper rotation geometry d degree profile even F outer sphere
    point (F.projection point).val.fst rfl different).trans (old _)

theorem remote_exact (core v : Orbit F.map.node)
    (at_core : labels rotation geometry d degree profile even F sphere core = q (P).hub)
    (away : v ≠ core) (remote : ¬ (rotationPrimalGraph R).Adj core v) :
    EulerianSphere.degree R v =
      (CoreWheelRemote.graph P).degree
        (labels rotation geometry d degree profile even F sphere v) := by
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have different : q (F.projection point).val.fst ≠ q (P).hub := by
    intro same
    apply away
    apply (labels rotation geometry d degree profile even F sphere).injective
    exact (label_value rotation geometry d degree profile even F outer sphere point).trans
      (same.trans at_core.symm)
  have far : ¬ (CoreWheelRemote.graph P).Adj (q (P).hub)
      (q (F.projection point).val.fst) := by
    intro adjacent
    apply remote
    apply (NativeNormalizedLabels.adjacency F
      (faithful rotation geometry d degree profile even sphere) outer _ _).mpr
    change (CoreWheelRemote.graph P).Adj
      (labels rotation geometry d degree profile even F sphere core)
      (q (F.projection point).val.fst)
    rw [at_core]
    exact adjacent
  apply Nat.le_antisymm
  · calc
      _ ≤ G.degree (F.projection point).val.fst :=
        projected_upper rotation geometry d degree profile even F outer sphere
          point (F.projection point).val.fst rfl different
      _ = _ := by
        convert (CoreWheelRemote.degree P different far).symm using 1 <;>
          exact SimpleGraph.degree_instance_independent _ _ _
  · exact simple_lower rotation geometry d degree profile even F outer sphere _

theorem remote_image (core v : Orbit F.map.node)
    (at_core : labels rotation geometry d degree profile even F sphere core = q (P).hub)
    (away : v ≠ core) (remote : ¬ (rotationPrimalGraph R).Adj core v) :
    labels rotation geometry d degree profile even F sphere v ≠ q (P).hub ∧
      ¬ (CoreWheelRemote.graph P).Adj (q (P).hub)
        (labels rotation geometry d degree profile even F sphere v) := by
  constructor
  · intro same
    exact away ((labels rotation geometry d degree profile even F sphere).injective
      (same.trans at_core.symm))
  · intro adjacent
    apply remote
    apply (NativeNormalizedLabels.adjacency F
      (faithful rotation geometry d degree profile even sphere) outer core v).mpr
    change (CoreWheelRemote.graph P).Adj
      (labels rotation geometry d degree profile even F sphere core)
      (labels rotation geometry d degree profile even F sphere v)
    rw [at_core]
    exact adjacent

theorem remote_fives (core : Orbit F.map.node)
    (at_core : labels rotation geometry d degree profile even F sphere core = q (P).hub) :
    (NativeCoreCurvature.remoteFive R core).card ≤
      (CoreFringeCurvature.remoteFive (CoreWheelRemote.graph P) (q (P).hub)).card := by
  apply Finset.card_le_card_of_injOn (labels rotation geometry d degree profile even F sphere)
  · intro v member
    change v ∈ NativeCoreCurvature.remoteFive R core at member
    obtain ⟨away,remote,five⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨different,far⟩ := remote_image rotation geometry d degree profile even F
      outer sphere core v at_core away remote
    change labels rotation geometry d degree profile even F sphere v ∈
      CoreFringeCurvature.remoteFive (CoreWheelRemote.graph P) (q (P).hub)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,far,?_⟩
    exact (remote_exact rotation geometry d degree profile even F outer sphere
      core v at_core away remote).symm.trans five
  · intro v _ w _ same
    exact (labels rotation geometry d degree profile even F sphere).injective same

theorem frame (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (core : Orbit F.map.node)
    (at_core : labels rotation geometry d degree profile even F sphere core = q (P).hub) :
    (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
    (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
      5 ≤ EulerianSphere.degree R v) ∧
    (NativeCoreCurvature.remoteFive R core).card ≤ 12 := by
  have original := CoreWheelRemote.original_sphere P rotation sphere (fun v => by
    rcases degrees v with five | six
    · exact Or.inl ((G.degree_instance_independent v _ _).trans five)
    · exact Or.inr ((G.degree_instance_independent v _ _).trans six))
  refine ⟨upper rotation geometry d degree profile even F outer sphere core at_core
    (fun v => by rcases degrees v with h | h <;> omega),?_,?_⟩
  · intro v away remote
    obtain ⟨different,far⟩ := remote_image rotation geometry d degree profile even F
      outer sphere core v at_core away remote
    rw [remote_exact rotation geometry d degree profile even F outer sphere core v
      at_core away remote]
    exact original.1 _ different far
  · exact (remote_fives rotation geometry d degree profile even F outer sphere core at_core).trans
      original.2

end
end FourColor.NativeWheelCurvature
