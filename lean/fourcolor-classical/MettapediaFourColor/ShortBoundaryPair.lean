import MettapediaFourColor.ShortBoundaryAssembly
import MettapediaFourColor.StraightPoleTait

/-!
# Transport two poles through actual spherical cuts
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

/-- At most two distinct vertices have degree above six. -/
def TwoHigh (A : SimpleGraph V) : Prop :=
  ∀ v w, v ≠ w → 7 ≤ A.degree v → 7 ≤ A.degree w →
    ∀ a, 7 ≤ A.degree a → a = v ∨ a = w

omit [DecidableEq V] in
theorem inherited_pair {W : Type} [Fintype W] {K : SimpleGraph W}
    (cut : Below G K) (few : TwoHigh G) : TwoHigh K := by
  obtain ⟨i,m⟩ := cut
  have bound (x : W) : K.degree x ≤ G.degree (i x) := by
    have le := m x
    rwa [ncardDegree,ncardDegree] at le
  intro v w ne hv hw a ha
  exact (few _ _ (fun eq => ne (i.injective eq)) (hv.trans (bound v))
    (hw.trans (bound w)) (i a) (ha.trans (bound a))).imp
      (fun e => i.injective e) (fun e => i.injective e)

include sphere core in
theorem two_poles (cap : Capped G) (few : TwoHigh G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  apply Straight.Sphere.at_most_two (D) (S) g conn
  intro a b ne high other x hx
  have uniq := unique_edges (D) (S) g conn.1
  obtain ⟨d,fd,sd⟩ := sizes rotation sphere core a
  obtain ⟨e,fe,se⟩ := sizes rotation sphere core b
  obtain ⟨f,ff,sf⟩ := sizes rotation sphere core x
  rw [dual_degree (D) (S) uniq,sd] at high
  rw [dual_degree (D) (S) uniq,se] at other
  rw [dual_degree (D) (S) uniq,sf] at hx
  have diff : d.fst ≠ e.fst := fun eq =>
    ne (fd.symm.trans ((same_face rotation sphere core d e eq).trans fe))
  rcases few _ _ diff high other _ hx with l|r
  · exact .inl (ff.symm.trans ((same_face rotation sphere core f d l).trans fd))
  exact .inr (ff.symm.trans ((same_face rotation sphere core f e r).trans fe))

include sphere in
theorem pair_colourable (few : TwoHigh G) : G.Colorable 4 := by
  apply assemble rotation sphere
  intro W _ _ B r geo cut reduced cap _ _
  exact two_poles r geo reduced cap (inherited_pair cut few)

end
end FourColor.ShortBoundary
