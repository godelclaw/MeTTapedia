import MettapediaFourColor.StraightPoleSixteenGain
import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# Transport of pentagon exposure through the dual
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


omit [DecidableEq V] in
theorem pressure_map {U : Type} [Fintype U] {K : SimpleGraph U} [K.LocallyFinite]
    (f : K →g G) (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a)) :
    sevenCount K + (exposedFives K).card ≤ sevenCount G + (exposedFives G).card := by
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn f _ (inj.injOn)
    intro x h
    obtain ⟨_,d⟩ := Finset.mem_filter.mp h
    have e : G.degree (f x) = 7 := (deg x).symm.trans d
    simp [LargeFaces, e]
  · apply Finset.card_le_card_of_injOn f _ (inj.injOn)
    intro p h
    obtain ⟨m,a,e,ha,h⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨?_,f a,f.map_adj e,ha.trans_eq (deg a),?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(deg p).symm.trans (Finset.mem_filter.mp m).2⟩
    rcases h with l|⟨b,t,large⟩
    · exact .inl (l.trans_eq (deg a))
    exact .inr ⟨f b,f.map_adj t,large.trans_eq (deg b)⟩

include sphere core in
theorem sixteen_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (few : sevenCount G + (exposedFives G).card < 16) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  exact Straight.Sphere.sixteen_of_erase (D) (S) g conn
    (@erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure_edges rotation sphere core smaller))
    ((pressure_map f inj deg).trans_lt few)

include sphere in
theorem sixteen_obstruction (smaller : FewerWithEdges G)
    (no : ¬G.Colorable 4) :
    16 ≤ sevenCount G + (exposedFives G).card := by
  have reduced := FourCycleDescent.core_edges rotation sphere smaller.cut no
  have cap := caps_edges rotation sphere reduced smaller.cut no
  exact le_of_not_gt fun t => no (sixteen_reduced rotation sphere reduced cap smaller t)

end
end FourColor.ShortBoundary
