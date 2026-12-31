import MettapediaFourColor.StraightRebateGain
import MettapediaFourColor.ShortBoundaryCredit

/-!
# Fourteen arbitrary high vertices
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

open Pay Pay.Angle.Isolated

omit [DecidableEq V] in
theorem rebate_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (kept : KeepsLarge G K) (few : Rebate.Light G) : Rebate.Light K := by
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
  exact lt_of_le_of_lt (Rebate.inherited j t
    (fun x mx y my => edge _ _ (large x mx) (large y my))) (few _ s)

include sphere core in
theorem rebate_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (choices : Rebate.Light G) : G.Colorable 4 := by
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
  have miss := rebate_kept (faithful_stars f inj deg) choices _ (Finset.Subset.refl _)
  exact Straight.Sphere.low_rebate_tait (D) (S) g conn erase miss

omit [Fintype V] [DecidableEq V] in
theorem rebate_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Rebate.Light B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo light count
  have smaller : FewerWithEdges B := by
    intro U _ _ K t s lt kept
    exact ih _ (lt.trans_eq count) K t s (rebate_kept kept light) rfl
  by_contra no
  have reduced := FourCycleDescent.core_edges r geo smaller.cut no
  have cap := caps_edges r geo reduced smaller.cut no
  exact no (rebate_reduced r geo reduced cap smaller light)

include sphere in
theorem rebate_colourable (light : Rebate.Light G) : G.Colorable 4 :=
  rebate_descent _ G rotation sphere light rfl

include sphere in
/-- No degree cap on the exceptional vertices and no size cap on the triangulation. -/
theorem fourteen_colourable (size : (LargeFaces G).card ≤ 14) : G.Colorable 4 :=
  rebate_colourable rotation sphere (Rebate.fourteen size)

include sphere in
theorem fifteen_six_colourable (size : (LargeFaces G).card ≤ 15)
    (hub : ∃ v ∈ LargeFaces G, 6 ≤ largeDegree G v) :
    G.Colorable 4 := by
  obtain ⟨v,hv,many⟩ := hub
  exact rebate_colourable rotation sphere (Rebate.six_in_fifteen size hv many)

end
end FourColor.ShortBoundary
