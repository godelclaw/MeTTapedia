import MettapediaFourColor.ParallelCapOddBudget
import MettapediaFourColor.NativeThreeFringeSupply

/-!
# Parallel seams strictly lower both odd budgets without degree-four fringe

Curvature forces two odd vertices off the seam of any actual spherical
cap whose other degrees are three, five or six. Complementary cap
interiors are disjoint. Each new seam tip costs at most one odd slot,
so both output odd counts strictly decrease.
-/
namespace FourColor.ParallelSeamOddCurvature

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core tip : V) (geometry : Geometry R)

include geometry in
theorem two_interior
    (edge : (rotationPrimalGraph R).Adj core tip)
    (profile : ∀ v, v ≠ core → v ≠ tip →
      degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6) :
    2 ≤ (ParallelCapOddBudget.interior R core tip).card := by
  have different := edge.ne
  have terms (v : V) : (6 - (degree R v : ℤ)) ≤
      (if v = core then 6 - (degree R core : ℤ) else 0) +
      (if v = tip then 6 - (degree R tip : ℤ) else 0) +
      3 * (if v ∈ ParallelCapOddBudget.interior R core tip then (1 : ℤ) else 0) := by
    by_cases first : v = core
    · subst v
      simp [ParallelCapOddBudget.interior,different]
    · by_cases second : v = tip
      · subst v
        simp [ParallelCapOddBudget.interior,different.symm]
      · rcases profile v first second with three | five | six
        · norm_num [ParallelCapOddBudget.interior,first,second,three,Nat.odd_iff]
        · norm_num [ParallelCapOddBudget.interior,first,second,five,Nat.odd_iff]
        · norm_num [ParallelCapOddBudget.interior,first,second,six,Nat.odd_iff]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  rw [curvature R geometry] at total
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  rw [← Finset.mul_sum] at total
  have count : (∑ v : V, if v ∈ ParallelCapOddBudget.interior R core tip then (1 : ℤ) else 0) =
      ((ParallelCapOddBudget.interior R core tip).card : ℤ) := by simp
  rw [count] at total
  have first := NativeTriangularMinimum.minimum_two R geometry core
  have second := NativeTriangularMinimum.minimum_two R geometry tip
  omega

end
end FourColor.ParallelSeamOddCurvature

namespace FourColor.NativeParallelNoFourDrop

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (outer : F.Dart)

local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => labels R a b geometry side separates F
local notation "c" => core R a b geometry side separates F
local notation "h" => tip R a b geometry side separates F

include source target different in
theorem off_seam_profile
    (old : ∀ v, v ≠ R.vertOf a → v ≠ R.vertOf (R.alpha a) →
      degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6) :
    ∀ v, v ≠ c → v ≠ h → degree S v = 3 ∨ degree S v = 5 ∨ degree S v = 6 := by
  intro v away atTip
  have off := NativeParallelJointOdd.off_boundary R a b geometry side separates F v away atTip
  have differentCore : L v ≠ R.vertOf a := by
    intro same
    exact off (Finset.mem_insert.mpr (Or.inl same))
  rw [NativeParallelCapFrame.unchanged R a b source target geometry side separates
    different F outer v off]
  apply old (L v) differentCore
  intro same
  exact off (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr same)))

variable (N : NativeParallelCapGeometry.Form R a b (fun f => ¬ side f)
  (NativeParallelCapFrame.complement_cut R a b side separates))
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq
variable (other : N.Dart)

local notation "reverseCut" => NativeParallelCapFrame.complement_cut R a b side separates
local notation "T" => NativeTriangularRealization.rotation N.toForm other
local notation "c₂" => core R a b geometry (fun f => ¬ side f) reverseCut N
local notation "h₂" => tip R a b geometry (fun f => ¬ side f) reverseCut N

include source target different in
theorem both_strict
    (old : ∀ v, v ≠ R.vertOf a → v ≠ R.vertOf (R.alpha a) →
      degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6) :
    (NativeCoreParity.oddOutside S c).card + 1 ≤
        (NativeCoreParity.oddOutside R (R.vertOf a)).card ∧
      (NativeCoreParity.oddOutside T c₂).card + 1 ≤
        (NativeCoreParity.oddOutside R (R.vertOf a)).card := by
  have leftEdge := NativeParallelCapFrame.seam_edge R a b source target geometry
    side separates F outer
  have rightEdge := NativeParallelCapFrame.seam_edge R a b source target geometry
    (fun f => ¬ side f) reverseCut N other
  have left := ParallelSeamOddCurvature.two_interior S c h
    (NativeTriangularRealization.geometry F.toForm outer) leftEdge
    (off_seam_profile R a b source target geometry side separates different F outer old)
  have right := ParallelSeamOddCurvature.two_interior T c₂ h₂
    (NativeTriangularRealization.geometry N.toForm other) rightEdge
    (off_seam_profile R a b source target geometry (fun f => ¬ side f) reverseCut
      different N other old)
  have joint := NativeParallelJointOdd.joint_interior R a b source target geometry
    side separates different F outer N other
  have leftCount := ParallelCapOddBudget.count S c h leftEdge
  have rightCount := ParallelCapOddBudget.count T c₂ h₂ rightEdge
  split_ifs at joint leftCount rightCount <;> omega

include source target geometry in
theorem strict_darts : Nat.card (S).D < Nat.card R.D ∧ Nat.card (T).D < Nat.card R.D := by
  constructor
  · have size : Nat.card (S).D ≤
        Nat.card (NativeParallelCapGeometry.raw R a b side separates).D := F.size_le
    exact size.trans_lt (NativeParallelCapGeometry.strict_darts R a b source target
      geometry side separates)
  · have size : Nat.card (T).D ≤ Nat.card
        (NativeParallelCapGeometry.raw R a b (fun f => ¬ side f) reverseCut).D := N.size_le
    exact size.trans_lt (NativeParallelCapGeometry.strict_darts R a b source target
      geometry (fun f => ¬ side f) reverseCut)

end
end FourColor.NativeParallelNoFourDrop
