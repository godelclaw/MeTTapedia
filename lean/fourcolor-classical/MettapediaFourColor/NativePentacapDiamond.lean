import MettapediaFourColor.NativePentacapSupply
import MettapediaFourColor.PentagonalDiamondFaceReduction

/-!
# The supplied native pentacap contains the shared diamond pattern

Exact original duality identifies the five neighbours of the supplied
source vertex with the neighbouring dual faces. Their original degrees
therefore supply the existing four-face reconstruction law.
-/
namespace FourColor.NativePentacapDiamond

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking
open NativeTriangularDual PentagonalCoronaGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local notation "P" => primalDartEquiv N (simple rotation sphere (NativeFiveSixDual.low degrees))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem pattern_of_pentacap (v : V) (five : G.degree v = 5)
    (neighbours : ∀ w, G.Adj v w → G.degree w = 5) :
    ∃ root : (H).Dart, PentagonalDiamond.FaceLengths D root := by
  obtain ⟨w,adjacent⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  let d : G.Dart := ⟨(v,w),adjacent⟩
  have step (a : G.Dart) : (D).toRotationSystem.phi (P a) = P ((R).rho a) := by
    have transport := primalDartEquiv_phi N
      (simple rotation sphere (NativeFiveSixDual.low degrees)) a
    change P ((N).phi a) = (D).toRotationSystem.phi (P a) at transport
    rw [face_step] at transport
    exact transport.symm
  have power (n : ℕ) : ((D).toRotationSystem.phi ^ n) (P d) = P (((R).rho ^ n) d) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,step,pow_succ',Equiv.Perm.mul_apply]
  have source (n : ℕ) : (((R).rho ^ n) d).fst = v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ((R).vert_rho _).trans ih
  refine ⟨P d,?_,?_⟩
  · exact (graph_face_period rotation sphere (NativeFiveSixDual.low degrees) d).trans five
  · intro i _ _
    unfold center
    rw [power]
    let a := ((R).rho ^ i.val) d
    have reverse : (P a).symm = P a.symm :=
      (primalDartEquiv_alpha N (simple rotation sphere (NativeFiveSixDual.low degrees)) a).symm
    rw [reverse,graph_face_period]
    exact neighbours a.snd (by
      have actual := a.adj
      rwa [source i.val] at actual)

include sphere degrees in
theorem from_unfilled (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ root : (H).Dart, PentagonalDiamond.FaceLengths D root := by
  obtain ⟨v,five,neighbours⟩ :=
    NativePentacapSupply.from_unfilled rotation sphere degrees C unfilled
  exact pattern_of_pentacap rotation sphere degrees v five neighbours

end
end FourColor.NativePentacapDiamond
