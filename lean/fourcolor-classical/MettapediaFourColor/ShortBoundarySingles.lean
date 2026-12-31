import MettapediaFourColor.ShortBoundaryProjection
import MettapediaFourColor.ShortBoundaryExcess
import MettapediaFourColor.StraightSoleEscape

/-!
# Shared sevens and the remaining pentagons on the original triangulation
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

open Straight.Surround.Pay.Singles Straight.Surround.Station

variable {U : Type} [Fintype U] {K : SimpleGraph U} [K.LocallyFinite]

omit [DecidableEq V] in
theorem private_map (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (onto : Function.Surjective f) :
    (Pay.Singles.Unique K → Pay.Singles.Unique G) ∧
    (remainder K).card = (remainder G).card ∧ total K = total G := by
  let j : U ↪ V := ⟨f,inj⟩
  have nbr (x : U) : (K.neighborFinset x).map j = G.neighborFinset (j x) :=
    faithful_neighbours f inj degree x
  have adj (x y : U) : K.Adj x y ↔ G.Adj (j x) (j y) := by
    rw [← mem_neighborFinset,← mem_neighborFinset,← nbr]
    rw [Finset.mem_map']
  have site (x : U) : station K x = soleFive ↔ station G (j x) = soleFive := by
    have same : largeDegree K x = largeDegree G (j x) := by
      unfold largeDegree
      rw [← nbr, Finset.filter_map, Finset.card_map]
      simp only [degree,Function.comp_def]
      rfl
    rw [sole_iff,sole_iff,← large_iff,← large_iff,← joint_iff,← joint_iff,same,degree]
    rfl
  have own (p v : U) : Own K p v ↔ Own G (j p) (j v) := by
    rw [Own,Own,site,adj,degree]
    rfl
  have paired (p : U) : Pay.Singles.Paired K p ↔ Pay.Singles.Paired G (j p) := by
    constructor
    · rintro ⟨v,h⟩
      exact ⟨_,(own _ _).mp h⟩
    rintro ⟨v,h⟩
    obtain ⟨a,rfl⟩ := onto v
    exact ⟨a,(own _ _).mpr h⟩
  have used (v : U) : Used K v ↔ Used G (j v) := by
    constructor
    · rintro ⟨p,h⟩
      exact ⟨_,(own _ _).mp h⟩
    rintro ⟨p,h⟩
    obtain ⟨a,rfl⟩ := onto p
    exact ⟨a,(own _ _).mpr h⟩
  refine ⟨?_,?_,?_⟩
  · intro one x a b h e d p q
    obtain ⟨v,rfl⟩ := onto x
    obtain ⟨s,rfl⟩ := onto a
    obtain ⟨t,rfl⟩ := onto b
    exact congrArg f (one ((degree v).trans h) ((adj _ s).mpr e) ((adj _ t).mpr d)
      ((site s).mpr p) ((site t).mpr q))
  · have m : (remainder K).map j = remainder G := by
      ext x
      obtain ⟨t,rfl⟩ := onto x
      change j t ∈ _ ↔ j t ∈ _
      rw [Finset.mem_map']
      simp only [remainder,Fives,Finset.mem_filter,Finset.mem_univ,degree,paired]
      rfl
    rw [← m,Finset.card_map]
  have m : (LargeFaces K).map j = LargeFaces G := by
    ext x
    obtain ⟨t,rfl⟩ := onto x
    change j t ∈ _ ↔ j t ∈ _
    rw [Finset.mem_map']
    simp [LargeFaces,degree,j]
  rw [total,total,← m,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Pay.Singles.charge,used,degree]
  rfl

include sphere core
theorem private_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (fail : ¬G.Colorable 4) :
    Pay.Singles.Unique G ∧ (remainder G).card = 12 + total G := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  have bad : ¬TaitColorable H := fun h =>
    fail (original_colourable rotation sphere core
      ((rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr h))
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  have thin : ¬CrowdedHigh (dual (D) (S)) := crowd_map f inj deg clear
  let x : V := sphere.connected.nonempty.some
  obtain ⟨y,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := x)).mp
    (lt_of_lt_of_le (by decide : 0 < 5) (core.2.2.1 x))
  let d : G.Dart := ⟨(x,y),e⟩
  obtain ⟨one,m,n⟩ := private_map f inj deg
    (stars_onto f inj deg sphere.connected (dartOrbitFace (RS) (P d)))
  rw [← m,← n]
  exact ⟨one (Straight.Sphere.private_spacing (D) (S) g conn (.inr thin) bad),
    Straight.Sphere.private_balance (D) (S) g conn (.inr thin) bad⟩

theorem private_pair_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (pair : ¬Pay.Singles.Unique G) : G.Colorable 4 := by
  by_contra fail
  exact pair (private_original rotation sphere core cap clear fail).1

theorem few_unpaired_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (few : (remainder G).card < 12 + total G) : G.Colorable 4 := by
  by_contra fail
  exact few.ne (private_original rotation sphere core cap clear fail).2

end
end FourColor.ShortBoundary
