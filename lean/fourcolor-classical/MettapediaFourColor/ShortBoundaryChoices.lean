import MettapediaFourColor.StraightPoleChoicesGain
import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.ShortBoundaryFaithful

/-!
# A hereditary bound on independent sets of large vertices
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
theorem limit_kept {k : ℕ} {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (kept : KeepsLarge G K) (few : ChoiceLimit G k) : ChoiceLimit K k := by
  obtain ⟨j,bound,edge⟩ := kept
  intro t sub sep
  have large (x : W) (m : x ∈ t) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp (sub m)).2
  rw [← Finset.card_map (f := j) (s := t)]
  apply few
  · intro x mem
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (bound _ (large y hy)).trans_eq (ncardDegree G _)⟩
  intro x hx y hy adj
  obtain ⟨a,ma,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hy
  exact sep _ ma _ mb (edge _ _ (large a ma) (large b mb) adj)

omit [DecidableEq V] in
theorem choices_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (kept : KeepsLarge G K) (few : ThreeLargeChoices G) : ThreeLargeChoices K :=
  limit_kept (k := 3) kept few

include sphere core in
theorem choices_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (choices : ThreeLargeChoices G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  exact Straight.Sphere.choices_tait (D) (S) g conn
    (@erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure_edges rotation sphere core smaller))
    (choices_kept (faithful_stars f inj deg) choices)

omit [Fintype V] [DecidableEq V] in
theorem descent_by_choice_limit (k : ℕ)
    (step : ∀ {W : Type} [Fintype W] [DecidableEq W] {K : SimpleGraph W} (r : Data K),
      SphericalSixStarSupply.Sphere K r → Core K → Capped K → FewerWithEdges K →
      ChoiceLimit K k → K.Colorable 4) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      ChoiceLimit B k → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo choices count
  have smaller : FewerWithEdges B := by
    intro U _ _ K t s lt kept
    exact ih _ (lt.trans_eq count) K t s (limit_kept kept choices) rfl
  by_contra no
  have reduced := FourCycleDescent.core_edges r geo smaller.cut no
  have cap := caps_edges r geo reduced smaller.cut no
  exact no (step r geo reduced cap smaller choices)

omit [Fintype V] [DecidableEq V] in
theorem choices_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      ThreeLargeChoices B → Nat.card B.Dart = n → B.Colorable 4 :=
  descent_by_choice_limit 3 (fun r geo reduced cap smaller choices =>
    choices_reduced r geo reduced cap smaller choices) n

include sphere in
theorem choices_colourable (choices : ThreeLargeChoices G) : G.Colorable 4 :=
  choices_descent _ G rotation sphere choices rfl

include sphere in
theorem three_cliques_colourable (label : V → Fin 3)
    (edges : ∀ a ∈ LargeFaces G, ∀ b ∈ LargeFaces G, a ≠ b → label a = label b → G.Adj a b) :
    G.Colorable 4 :=
  choices_colourable rotation sphere (three_cliques label edges)

end
end FourColor.ShortBoundary
