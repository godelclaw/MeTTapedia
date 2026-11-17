import MettapediaFourColor.CoreWheelFacialParity

/-!
# Original wheel normalization supplies the native minimum degree

Exterior vertices lose zero or two original incidences. The distinct free
vertices remain distinct actual neighbours of the contracted core. Thus
an original five/six sphere supplies the minimum-three native domain,
including the core, without assuming an admissible continuation schedule.
-/
namespace FourColor.CoreWheelFacialDomain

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
  (F : CoreWheelFacialNormalization.Form rotation geometry d degree profile even)

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj :=
  fun _ _ => Classical.propDecidable _

variable (sphere : SphericalSixStarSupply.Sphere G rotation) (outer : F.Dart)
local notation "R" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" =>
  NativeWheelCurvature.labels rotation geometry d degree profile even F.toForm sphere

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem free_quotient_injective : Function.Injective (fun i => q ((P).free i)) := by
  intro i j same
  apply CoreWheelFacialCounts.free_injective rotation geometry d degree profile even
  exact CoreRemoteQuotient.singleton q (P).hub (CoreWheelRemote.single_core P)
    (JointWheelQuotient.quotient_free_ne_hub
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i) same

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem free_adjacent (i : EvenWheelBoundaryReading.Index n) :
    (CoreWheelRemote.graph P).Adj (q (P).hub) (q ((P).free i)) := by
  have petal := JointWheelQuotient.quotient_petal
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
  have away := JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
  have edge := SimpleGraph.map_adj_apply' (f := q) ((P).free_adj i)
    (fun same => away (same.symm.trans petal))
  change (G.map q).Adj (q (P).hub) (q ((P).free i))
  rw [← (show q ((P).petal i) = q (P).hub from petal)]
  exact edge

theorem core_lower (core : Orbit F.map.node) (atCore : L core = q (P).hub) :
    n + 5 ≤ EulerianSphere.degree R core := by
  let f (i : EvenWheelBoundaryReading.Index n) :
      (CoreWheelRemote.graph P).neighborSet (q (P).hub) :=
    ⟨q ((P).free i),free_adjacent rotation geometry d degree profile even i⟩
  have injective : Function.Injective f := by
    intro i j same
    exact free_quotient_injective rotation geometry d degree profile even
      (congrArg Subtype.val same)
  have count := Fintype.card_le_of_injective f injective
  rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] at count
  have lower := NativeWheelCurvature.simple_lower rotation geometry d degree profile even
    F.toForm outer sphere core
  rw [atCore] at lower
  exact count.trans lower

theorem noncore_lower (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (core v : Orbit F.map.node) (atCore : L core = q (P).hub) (away : v ≠ core) :
    3 ≤ EulerianSphere.degree R v := by
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  let u := (F.projection point).val.fst
  have outside : q u ≠ q (P).hub := by
    intro same
    apply away
    apply (L).injective
    exact (NativeWheelCurvature.label_value rotation geometry d degree profile even
      F.toForm outer sphere point).trans (same.trans atCore.symm)
  have loss := CoreWheelFacialParity.degree_loss rotation geometry d degree profile even
    F sphere outer point u outside rfl
  change 3 ≤ EulerianSphere.degree R ((R).vertOf point)
  change EulerianSphere.degree R ((R).vertOf point) +
    (if ∃ i, u = (P).free i then 2 else 0) = G.degree u at loss
  rcases degrees u with h | h <;> rw [h] at loss <;> split_ifs at loss <;> omega

theorem minimum (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (core : Orbit F.map.node) (atCore : L core = q (P).hub) :
    ∀ v, 3 ≤ EulerianSphere.degree R v := by
  intro v
  by_cases same : v = core
  · subst v
    have lower := core_lower rotation geometry d degree profile even F sphere outer core atCore
    omega
  · exact noncore_lower rotation geometry d degree profile even F sphere outer degrees
      core v atCore same

end
end FourColor.CoreWheelFacialDomain
