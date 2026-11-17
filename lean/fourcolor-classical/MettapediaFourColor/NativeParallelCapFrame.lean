import MettapediaFourColor.NativeParallelCapTriangles
import MettapediaFourColor.NativeUpperSixOddBudget

/-!
# Both normalized parallel caps return to the low-fringe domain

Complementary triangular incidences partition the original source star.
Minimum degree two on the opposite cap bounds both seam degrees by four
when the source degrees are at most six. Off-seam degrees are unchanged.
Euler directly pays the twelve-odd resource for each actual cap.
-/
namespace FourColor.NativeParallelCapFrame

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

include separates in
theorem complement_cut : NativeFaceSideRotation.Cut R (fun f => ¬ side f) (cut R a b) := by
  intro x
  have old := separates x
  tauto

variable (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

local notation "raw" => NativeParallelCapGeometry.raw R a b side separates
local notation "L" => labels R a b geometry side separates F
local notation "c" => core R a b geometry side separates F
local notation "h" => tip R a b geometry side separates F

private theorem boundary_left (p : OrbitFace R → Prop) (v : V)
    (member : v ∈ boundary R a) : v ∈ NativeFaceShores.left R (boundary R a) p := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl member⟩

include source target different in
theorem seam_upper (outer : F.Dart) (v : Orbit F.map.node)
    (seam : L v ∈ boundary R a) (old : degree R (L v) ≤ 6) :
    degree (NativeTriangularRealization.rotation F.toForm outer) v ≤ 4 := by
  let reverse : OrbitFace R → Prop := fun f => ¬ side f
  have reverseCut := complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry
    reverse reverseCut different
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let opposite := NativeParallelCapGeometry.raw R a b reverse reverseCut
  obtain ⟨point,_⟩ := N.onto (opposite.vertOf
    (NativeParallelCapGeometry.outer R a b reverse reverseCut))
  have member : L v ∈ NativeFaceShores.left R (boundary R a) reverse :=
    boundary_left R a reverse (L v) seam
  have low := minimum_triangles R a b geometry reverse reverseCut different N point (L v) member
  have split := complementary_count R side (L v)
  rw [degree_count R a b geometry side separates different F outer v]
  change 2 ≤ (triangles R (fun f => ¬ side f) (L v)).card at low
  omega

include geometry different in
theorem upper (outer : F.Dart) (old : ∀ v, degree R v ≤ 6) :
    ∀ v, degree (NativeTriangularRealization.rotation F.toForm outer) v ≤ 6 := by
  intro v
  rw [degree_count R a b geometry side separates different F outer v]
  have included : triangles R side (L v) ⊆ R.dartsAt (L v) := by
    intro x member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_triangles R side (L v) x).mp member |>.2⟩
  exact (Finset.card_le_card included).trans (old _)

include source target different in
theorem unchanged (outer : F.Dart) (v : Orbit F.map.node) (away : L v ∉ boundary R a) :
    degree (NativeTriangularRealization.rotation F.toForm outer) v = degree R (L v) := by
  rw [degree_count R a b geometry side separates different F outer v]
  have member := NativeFaceSideShore.member R (boundary R a) side
    (rawLabels R a b geometry side separates F v)
  change L v ∈ NativeFaceShores.left R (boundary R a) side at member
  unfold triangles EulerianSphere.degree RotationSystem.dartsAt
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro label
    have selected := (NativeFaceShores.left_iff R geometry (boundary R a) (cut R a b) side
      (endpoints R a b source target) separates x (by simpa only [label] using away)).mp
        (by simpa only [label] using member)
    exact ⟨selected,label⟩

include source target in
theorem adjacency (outer : F.Dart) (u v : Orbit F.map.node) :
    (rotationPrimalGraph (NativeTriangularRealization.rotation F.toForm outer)).Adj u v ↔
      (rotationPrimalGraph R).Adj (L u) (L v) :=
  (NativeRotationFacialNormalization.adjacency (raw) F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) outer u v).trans
      (NativeFaceSideShore.adjacency R (boundary R a) side (cut R a b) separates geometry
        (endpoints R a b source target) (boundary_edges R a b)
        (NativeParallelCapGeometry.outer R a b side separates) _ _)

include source target in
theorem seam_edge (outer : F.Dart) :
    (rotationPrimalGraph (NativeTriangularRealization.rotation F.toForm outer)).Adj (c) (h) := by
  apply (adjacency R a b source target geometry side separates F outer _ _).mpr
  rw [label_core,label_tip]
  exact ⟨a,rfl,rfl⟩

include source target different in
theorem remote_minimum (outer : F.Dart)
    (old : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    ∀ v, v ≠ c → ¬ (rotationPrimalGraph
      (NativeTriangularRealization.rotation F.toForm outer)).Adj c v →
        5 ≤ degree (NativeTriangularRealization.rotation F.toForm outer) v := by
  intro v away remote
  have notTip : v ≠ h := fun same => remote (same.symm ▸ seam_edge R a b source target
    geometry side separates F outer)
  have outside : L v ∉ boundary R a := by
    simp only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · intro same
      exact away (labels_injective R a b geometry side separates F
        (same.trans (label_core R a b geometry side separates F).symm))
    · intro same
      exact notTip (labels_injective R a b geometry side separates F
        (same.trans (label_tip R a b geometry side separates F).symm))
  rw [unchanged R a b source target geometry side separates different F outer v outside]
  rcases old (L v) with five | six <;> omega

include source target different in
theorem frame (outer : F.Dart) (old : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    (∀ v, v ≠ c → degree (NativeTriangularRealization.rotation F.toForm outer) v ≤ 6) ∧
    (∀ v, v ≠ c → ¬ (rotationPrimalGraph
      (NativeTriangularRealization.rotation F.toForm outer)).Adj c v →
        5 ≤ degree (NativeTriangularRealization.rotation F.toForm outer) v) ∧
    (NativeCoreParity.oddOutside
      (NativeTriangularRealization.rotation F.toForm outer) c).card ≤ 12 ∧
    ∃ v, (rotationPrimalGraph (NativeTriangularRealization.rotation F.toForm outer)).Adj c v ∧
      degree (NativeTriangularRealization.rotation F.toForm outer) v ≤ 4 := by
  have high := upper R a b geometry side separates different F outer
    (fun v => by rcases old v with five | six <;> omega)
  refine ⟨fun v _ => high v,
    remote_minimum R a b source target geometry side separates different F outer old,
    NativeUpperSixOddBudget.supplied _
      (NativeTriangularRealization.geometry F.toForm outer) high _,
    h,seam_edge R a b source target geometry side separates F outer,?_⟩
  apply seam_upper R a b source target geometry side separates different F outer
  · rw [label_tip]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rcases old (L h) with five | six <;> omega

end
end FourColor.NativeParallelCapFrame
