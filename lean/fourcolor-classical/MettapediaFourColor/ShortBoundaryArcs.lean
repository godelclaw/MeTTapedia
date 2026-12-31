import MettapediaFourColor.ShortBoundaryDemand
import MettapediaFourColor.StraightRouteEscape

/-!
# Short arcs on the original triangulation

Each edge of either arc maps to a real edge of the original graph.
The degree and neighbour tests retain their full meaning.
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
theorem arc_map (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (onto : Function.Surjective f)
    (supply : ArcSupply K) : ArcSupply G := by
  let j : U ↪ V := ⟨f,inj⟩
  have nbr (x : U) : (K.neighborFinset x).map j = G.neighborFinset (j x) :=
    faithful_neighbours f inj degree x
  have adj (x y : U) : K.Adj x y ↔ G.Adj (j x) (j y) := by
    rw [← mem_neighborFinset,← mem_neighborFinset,← nbr,Finset.mem_map']
  have reach (x y : U) (t : ReachHigh K x y) : ReachHigh G (j x) (j y) := by
    rcases t with xy|⟨low,a,u,v⟩
    · exact .inl ((adj _ _).mp xy)
    refine .inr ⟨?_,j a,(adj _ _).mp u,(adj _ _).mp v⟩
    rintro ⟨p,h,d⟩
    obtain ⟨b,rfl⟩ := onto p
    exact low ⟨b,(adj x b).mpr h,d.trans_eq (degree b).symm⟩
  have arc {h a b} (r : ShortArc K h a b) : ShortArc G (j h) (j a) (j b) := by
    obtain ⟨l,w,ne,far,k⟩ := r
    refine ⟨f.map_rel' l,f.map_rel' w,inj.ne ne,(adj a b).not.mp far,?_⟩
    rcases k with ⟨m,e,u,v⟩|⟨m,n,e,t,u,v,q⟩
    · exact .inl ⟨_,f.map_rel' e,f.map_rel' u,f.map_rel' v⟩
    exact .inr ⟨_,_,f.map_rel' e,f.map_rel' t,f.map_rel' u,f.map_rel' v,f.map_rel' q⟩
  have pair {h a b} (r : Close K h a b) : Close G (j h) (j a) (j b) := by
    rcases r with r|⟨limit,bare,v,e,k,d⟩
    · exact .inl (arc r)
    refine .inr ⟨(degree h).symm.trans_le limit,⟨(degree b).symm.trans bare.1,?_⟩,
      j v,arc e,f.map_rel' k,(degree v).symm.trans d⟩
    rintro ⟨p,edge,high⟩
    obtain ⟨y,rfl⟩ := onto p
    exact bare.2 ⟨y,(adj b y).mpr edge,high.trans_eq (degree y).symm⟩
  intro X test many
  let B := Finset.univ.filter fun p => j p ∈ X
  have hit (x) : x ∈ B ↔ j x ∈ X := by simp [B]
  have size : B.map j = X := by
    ext x
    obtain ⟨a,rfl⟩ := onto x
    change j a ∈ _ ↔ j a ∈ _
    rw [Finset.mem_map', hit]
  have fives : (Fives K).map j = Fives G := by
    ext x
    obtain ⟨a,rfl⟩ := onto x
    change j a ∈ _ ↔ j a ∈ _
    rw [Finset.mem_map']
    simp [Fives,j,degree]
  have small : Tested K B := fun p m => (degree p).trans (test _ ((hit p).mp m))
  rw [← fives,← size,Finset.card_map,Finset.card_map] at many
  obtain ⟨h,⟨high,full,dense⟩,a,ma,b,mb,hit'⟩ := supply B small many
  refine ⟨j h,⟨high.trans_eq (degree h),?_,?_⟩,j a,(hit a).mp ma,j b,(hit b).mp mb,pair hit'⟩
  · have sub : (requests K B h).map j ⊆ requests G X (j h) := by
      intro x m
      obtain ⟨t,mt,rfl⟩ := Finset.mem_map.mp m
      obtain ⟨tB,th⟩ := Finset.mem_filter.mp mt
      exact Finset.mem_filter.mpr ⟨(hit t).mp tB,reach t h th⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_map] at le
    rw [degree] at full
    exact full.trans_le le
  have sub : (spokeSet K B h).map j ⊆ spokeSet G X (j h) := by
    intro x m
    obtain ⟨t,mt,rfl⟩ := Finset.mem_map.mp m
    obtain ⟨tB,th⟩ := Finset.mem_filter.mp mt
    exact Finset.mem_filter.mpr ⟨(hit t).mp tB,(adj t h).mp th⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_map] at le
  exact ((degree h).symm.trans_le dense).trans (Nat.add_le_add_right le _)

include sphere core
theorem arcs_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (fail : ¬G.Colorable 4) : ArcSupply G := by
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
  exact arc_map f inj deg (stars_onto f inj deg sphere.connected (dartOrbitFace (RS) (P d)))
    (Straight.Sphere.all_routed (D) (S) g conn (.inr thin) bad).supply

theorem no_arcs_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (B : Finset V) (few : B.card ≤ 11)
    (none : ∀ h, Focus G (Fives G \ B) h →
      ∀ a ∈ Fives G \ B, ∀ b ∈ Fives G \ B, ¬Close G h a b) : G.Colorable 4 := by
  by_contra fail
  have test : Tested G (Fives G \ B) := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
  have left : (Fives G).card ≤ (Fives G \ B).card + B.card :=
    Finset.card_le_card_sdiff_add_card
  obtain ⟨h,m,a,u,b,v,c⟩ := arcs_original rotation sphere core cap clear fail _ test (by omega)
  exact none h m a u b v c

end
end FourColor.ShortBoundary
