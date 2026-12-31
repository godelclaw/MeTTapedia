import MettapediaFourColor.ShortBoundaryDemand
import MettapediaFourColor.StraightTriadEscape

/-!
# Three mutually adjacent pentagons on the original triangulation

In the absence of a colouring at least one of the three pentagons
can choose a high neighbour compatible with any adjacent pentagon.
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

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite]

open Flower

omit [DecidableEq V] in
theorem corners_map (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (onto : Function.Surjective f)
    (corners : CornerSupply K) : CornerSupply G := by
  let j : U ↪ V := ⟨f,inj⟩
  have nbr (x : U) : (K.neighborFinset x).map j = G.neighborFinset (j x) :=
    faithful_neighbours f inj degree x
  have adj (x y : U) : K.Adj x y ↔ G.Adj (j x) (j y) := by
    rw [← mem_neighborFinset,← mem_neighborFinset,← nbr,Finset.mem_map']
  have fixed (p) (m : Fixed K p) : Fixed G (f p) := by
    obtain ⟨h,⟨edge,high⟩,test⟩ := m
    refine ⟨f h,⟨f.map_rel' edge,high.trans_eq (degree h)⟩,?_⟩
    rcases test with large|private'
    · exact .inl (large.trans_eq (degree h))
    right
    intro q
    obtain ⟨q,rfl⟩ := onto q
    exact fun e d t => private' q ((adj p q).mpr e) ((degree q).trans d) ((adj q h).mpr t)
  intro p a b dp da db pa pb ab
  obtain ⟨p,rfl⟩ := onto p
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  exact Or.imp (fixed p) (Or.imp (fixed a) (fixed b))
    (corners ((degree p).trans dp) ((degree a).trans da) ((degree b).trans db)
      ((adj p a).mpr pa) ((adj p b).mpr pb) ((adj a b).mpr ab))

include sphere core
theorem corners_original (cap : Capped G) (clear : ¬CrowdedHigh G)
    (fail : ¬G.Colorable 4) : CornerSupply G := by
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
  exact corners_map f inj deg (stars_onto f inj deg sphere.connected (dartOrbitFace (RS) (P d)))
    (Straight.Sphere.mobile_supply (D) (S) g conn (.inr thin) bad).corners

theorem triad_colour (cap : Capped G) (clear : ¬CrowdedHigh G)
    {p a b : V} (dp : G.degree p = 5) (da : G.degree a = 5) (db : G.degree b = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (ab : G.Adj a b)
    (np : ¬Fixed G p) (na : ¬Fixed G a) (nb : ¬Fixed G b) : G.Colorable 4 := by
  by_contra fail
  rcases corners_original rotation sphere core cap clear fail dp da db pa pb ab with h|h|h
  · exact np h
  · exact na h
  · exact nb h

end
end FourColor.ShortBoundary
