import MettapediaFourColor.ShortBoundaryThirty
import MettapediaFourColor.StraightPoleStairGain

/-!
# Twelve direct pentagon contacts in a minimal obstruction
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


variable {U : Type} [Fintype U] {K : SimpleGraph U} [K.LocallyFinite]

omit [DecidableEq V] in
theorem stair_tax_map (f : K →g G) (inj : Function.Injective f)
    (degree : ∀ a, K.degree a = G.degree (f a)) (conn : G.Connected)
    (start : U) : stairTax K = stairTax G := by
  let j : U ↪ V := ⟨f,inj⟩
  have m : (LargeFaces K).map j = LargeFaces G := by
    ext x
    obtain ⟨t,rfl⟩ := stars_onto f inj degree conn start x
    change j t ∈ _ ↔ j t ∈ _
    rw [Finset.mem_map']
    simp [LargeFaces,degree,j]
  rw [stairTax,stairTax,← m,Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => congrArg (fun d => 3 * (d - 6) - d / 2) (degree v)

omit [DecidableEq V] in
theorem stair_contacts_map
    (f : K →g G) (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a)) :
    (exposedFives K).card ≤ (exposedFives G).card := by
  apply Finset.card_le_card_of_injOn f _ (inj.injOn)
  intro p h
  obtain ⟨m,a,e,ha,h⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_,f a,f.map_adj e,ha.trans_eq (deg a),?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(deg p).symm.trans (Finset.mem_filter.mp m).2⟩
  rcases h with l|⟨b,t,large⟩
  · exact .inl (l.trans_eq (deg a))
  exact .inr ⟨f b,f.map_adj t,large.trans_eq (deg b)⟩

include sphere core in
theorem stair_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (few : 3 * (exposedFives G).card < 36 + stairTax G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  exact Straight.Sphere.stair_of_erase (D) (S) g conn
    (@erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure_edges rotation sphere core smaller))
    (by
      let x : V := sphere.connected.nonempty.some
      obtain ⟨y,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := x)).mp
        (lt_of_lt_of_le (by decide : 0 < 5) (core.2.2.1 x))
      let d : G.Dart := ⟨(x,y),e⟩
      rw [stair_tax_map f inj deg sphere.connected (dartOrbitFace (RS) (P d))]
      exact (Nat.mul_le_mul_left 3 (stair_contacts_map f inj deg)).trans_lt few)

include sphere in
theorem stair_obstruction (smaller : FewerWithEdges G)
    (no : ¬G.Colorable 4) :
    36 + stairTax G ≤ 3 * (exposedFives G).card := by
  have reduced := FourCycleDescent.core_edges rotation sphere smaller.cut no
  have cap := caps_edges rotation sphere reduced smaller.cut no
  exact le_of_not_gt fun t => no (stair_reduced rotation sphere reduced cap smaller t)

end
end FourColor.ShortBoundary
