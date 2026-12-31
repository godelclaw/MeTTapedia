import MettapediaFourColor.ShortBoundaryAngle
import MettapediaFourColor.ShortBoundaryTwelve

/-!
# Bringing the ring repair and both Euler bounds into the same descent
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24RotationSystemPrimalFaceTransport GoertzelV24SimpleGraphTaitBridge
open L0NativeMinimumPerimeter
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
variable (core : Core G)
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "D" => data rotation sphere (low core)
local notation "P" => primalDartEquiv N (simple rotation sphere (low core))
local notation "RS" => Data.toRotationSystem H D
local notation "S" => graph_geometry rotation sphere (low core)
set_option synthInstance.maxSize 4096

open Augment.Local Augment.Local.Port.Height.Flood

open Straight.Surround

open Pay

/-- A surviving obstruction must meet all the tests on the
*same* induced vertex set, even after several separating cuts. -/
def Burden (G : SimpleGraph V) (t : Finset V) :=
  13 ≤ t.card ∧ 480 ≤ Angle.capacity G t ∧ Carries G t

def Unburdened (G : SimpleGraph V) [G.LocallyFinite] :=
  ∀ t ⊆ LargeFaces G, ¬Burden G t

omit [DecidableEq V] in
theorem burden_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (kept : KeepsLarge G K) (few : Unburdened G) : Unburdened K := by
  obtain ⟨j,bound,edge⟩ := kept
  intro t sub
  have large (x : W) (m : x ∈ t) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp (sub m)).2
  have s : t.map j ⊆ LargeFaces G := by
    intro x mem
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (bound _ (large y hy)).trans_eq (ncardDegree G _)⟩
  rintro ⟨many,angles,mass,u,subu,ind,big⟩
  apply few _ s
  have adj := fun a ma b mb => edge _ _ (large a ma) (large b mb)
  refine ⟨by rwa [Finset.card_map],angles.trans (Angle.inherited j t adj),
    mass.trans (Credit.inherited j t ?_),u.map j,Finset.map_subset_map.mpr subu,?_,?_⟩
  · exact fun x mx y my => edge _ _ (large x mx) (large y my)
  · intro x hx y hy adj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact ind _ ha _ hb (edge _ _ (large _ (subu ha)) (large _ (subu hb)) adj)
  · rwa [Finset.card_map]

include sphere core in
theorem burden_reduced (lib : Angle.Endgame) (cap : Capped G) (smaller : FewerWithEdges G)
    (choices : Unburdened G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  have erase := @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
    f inj deg (erasure_edges rotation sphere core smaller)
  have miss := burden_kept (faithful_stars f inj deg) choices _ (Finset.Subset.refl _)
  by_cases size : (LargeFaces (dual (D) (S))).card ≤ 12
  · exact Straight.Sphere.twelve_tait (D) (S) g conn lib erase size
  by_cases cost : Angle.capacity (dual (D) (S)) (LargeFaces (dual (D) (S))) < 480
  · exact Straight.Sphere.low_angle_tait (D) (S) g conn erase cost
  by_cases small : Credit.capacity (dual (D) (S)) (LargeFaces (dual (D) (S))) < 684
  · exact Straight.Sphere.low_credit_tait (D) (S) g conn erase small
  apply Straight.Sphere.four_choices_tait (D) (S) g conn erase
  intro u sub ind
  by_contra big
  exact miss ⟨by omega,le_of_not_gt cost,le_of_not_gt small,u,sub,ind,by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem burden_descent (lib : Angle.Endgame) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Unburdened B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo light count
  have smaller : FewerWithEdges B := by
    intro U _ _ K t s lt kept
    exact ih _ (lt.trans_eq count) K t s (burden_kept kept light) rfl
  by_contra no
  have reduced := FourCycleDescent.core_edges r geo smaller.cut no
  have cap := caps_edges r geo reduced smaller.cut no
  exact no (burden_reduced r geo reduced lib cap smaller light)

include sphere in
theorem burden_of_palette (lib : Angle.Endgame) (light : Unburdened G) : G.Colorable 4 :=
  burden_descent lib _ G rotation sphere light rfl

end
end FourColor.ShortBoundary
