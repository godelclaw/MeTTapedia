import MettapediaFourColor.ShortBoundaryFill

/-!
# Transporting the face budget to the original dual shore
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

open GoertzelV24NonisolatedFaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalEdgePresentation
open GoertzelV24RotationSystemPrimalGeometryTransport

local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local instance shortAdj : DecidableRel (H).Adj := Classical.decRel _

def mark (side : OrbitFace R → Prop) (f : OrbitFace R) : F2 := if side f then 1 else 0

def boundary (side : OrbitFace R → Prop) :=
  orbitFaceBoundaryLinearMap R (mark rotation side)

theorem low (core : Core G) (v : V) : 3 ≤ G.degree v :=
  (by decide : 3 ≤ 5).trans (core.2.2.1 v)

include sphere in
theorem width (core : Core G) (side : OrbitFace R → Prop) (cut : Finset (H).edgeSet)
    (crossing : ∀ e, e ∈ cut ↔ EdgeCrossesVertexSide (H) side e) :
    (trace (boundary rotation side)).card = cut.card := by
  let i := edgeEquiv (N) (simple rotation sphere (low core))
  have same (e : G.edgeSet) : boundary rotation side e ≠ 0 ↔ i e ∈ cut := by
    let d := chosenDart R e
    have eq : (R).edgeOf d = e := chosenDart_edgeOf R e
    rw [crossing,← mem_crossingEdgeFinset_iff,← eq]
    change orbitFaceBoundaryLinearMap R (mark rotation side) ((R).edgeOf d) ≠ 0 ↔ _
    rw [orbitFaceBoundaryLinearMap_apply_edgeOf R (two rotation sphere),
      NativeSphericalCycleCut.crosses_edge rotation sphere (low core)]
    by_cases a : side (dartOrbitFace R d) <;>
      by_cases b : side (dartOrbitFace R d.symm) <;>
      simp [mark,a,b,zmod2_add_self]
  have mapped : (SimpleCycleSupport.support (boundary rotation side)).map i.toEmbedding = cut := by
    ext e
    simp only [Finset.mem_map,SimpleCycleSupport.support,Finset.mem_filter,
      Finset.mem_univ,true_and,same]
    constructor
    · rintro ⟨a,member,rfl⟩
      exact member
    · intro member
      obtain ⟨a,rfl⟩ := i.surjective e
      exact ⟨a,member,rfl⟩
  rw [trace_card,← mapped,Finset.card_map]

include sphere in
theorem shore (core : Core G) (cap : Capped G) (side : OrbitFace R → Prop)
    (cut : Finset (H).edgeSet)
    (crossing : ∀ e, e ∈ cut ↔ EdgeCrossesVertexSide (H) side e) (size : cut.card ≤ 5) :
    (Finset.univ.filter side).card ≤ budget cut.card ∨
      (Finset.univ.filter fun f => ¬side f).card ≤ budget cut.card := by
  have cycle := range_orbitFaceBoundaryLinearMap_le_f2CycleSpace rotation (two rotation sphere)
    ⟨mark rotation side,rfl⟩
  obtain ⟨u,T,eq,le,zero⟩ := fill_short rotation sphere core cap cut.card size
    (boundary rotation side) cycle (width rotation sphere core side cut crossing)
  have geometry := EulerianSphere.ofSimple rotation sphere
  have original : (rotationPrimalGraph R).Connected := by
    simpa only [EulerianSimpleColouring.primal] using sphere.connected
  have conn := orbitFaceInteriorDual_connected_of_vertexCovered
    R (EulerianSphere.vertex_surjective R geometry) original geometry.cyclic
  have constant := (mem_ker_orbitFaceBoundaryLinearMap_iff_constant R (two rotation sphere)
    conn (u - mark rotation side)).mp
    (LinearMap.mem_ker.mpr (by rw [map_sub,eq];exact sub_self _))
  apply or_iff_not_imp_left.mpr
  intro first
  obtain ⟨f,member,off⟩ := Finset.not_subset.mp
    (show ¬ Finset.univ.filter side ⊆ T from fun sub => first ((Finset.card_le_card sub).trans le))
  apply le_trans (Finset.card_le_card ?_) le
  intro g inside
  by_contra absent
  have bad := constant f g
  simp [zero f off,zero g absent,mark,(Finset.mem_filter.mp member).2,
    (Finset.mem_filter.mp inside).2] at bad

end
end FourColor.ShortBoundary
