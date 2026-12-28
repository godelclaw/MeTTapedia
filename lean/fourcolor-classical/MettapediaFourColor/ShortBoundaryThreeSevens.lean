import MettapediaFourColor.ShortBoundaryPaired
import MettapediaFourColor.ShortBoundaryPairPieces
import MettapediaFourColor.StraightPoleThreeTait

/-!
# Up to three sevens in every maximal piece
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

/-- Both bounds survive every reduction in the short boundary scheme. -/
def ThreeSevens (A : SimpleGraph V) : Prop :=
  (∀ a, A.degree a ≤ 7) ∧ (LargeFaces A).card ≤ 3

omit [DecidableEq V] in
theorem below_three {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (i : W → V) (inj : Function.Injective i) (bound : ∀ x, K.degree x ≤ G.degree (i x))
    (h : ThreeSevens G) : (∀ x, K.degree x ≤ 7) ∧ (LargeFaces K).card ≤ 3 := by
  classical
  refine ⟨fun x => (bound x).trans (h.1 _), le_trans ?_ h.2⟩
  apply Finset.card_le_card_of_injOn i
  · intro x m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans (bound x)⟩
  exact inj.injOn

omit [DecidableEq V] in
theorem inherit_three {W : Type} [Fintype W] {K : SimpleGraph W}
    (cut : Below G K) (h : ThreeSevens G) : ThreeSevens K := by
  obtain ⟨i,m⟩ := cut
  apply below_three i i.injective _ h
  intro x
  have le := m x
  rwa [ncardDegree,ncardDegree] at le

include sphere core in
theorem three_reduced (cap : Capped G) (few : ThreeSevens G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  have h := @below_three V _ G _ _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
    f inj (fun v => (deg v).le) few
  exact Straight.Sphere.three_tait (D) (S) g conn h.1 h.2

omit [DecidableEq V] in
/-- Run the dart induction uniformly even at a single large vertex.
All capped cores use the same count and the same frontier proof. -/
theorem three_descent (few : ThreeSevens G) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Below G B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo cut count
  have smaller : Smaller B := by
    intro U _ _ K t s lt m
    exact ih _ (lt.trans_eq count) K t s (cut.trans m) rfl
  by_contra no
  have reduced := FourCycleDescent.core r geo smaller no
  exact no (three_reduced r geo reduced (caps r geo reduced smaller no) (inherit_three cut few))

include sphere in
theorem three_colourable (few : ThreeSevens G) : G.Colorable 4 :=
  three_descent few _ G rotation sphere ⟨Function.Embedding.refl _,fun _ => le_rfl⟩ rfl

end
end FourColor.ShortBoundary
