import MettapediaFourColor.NativeParallelCapFrame
import MettapediaFourColor.NativeOddPairExclusion
import MettapediaFourColor.NativeSimpleNormalization

/-!
# Joint odd-vertex accounting on two spherical caps

The seam is an actual edge. If its tip is odd, Fisk's obstruction supplies
another odd vertex outside that edge. Thus a newly odd seam tip on both
caps is paid by their disjoint interiors. Exact native face selections
supply the joint source bound.
-/
namespace FourColor.ParallelCapOddBudget
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core tip : V)

def interior : Finset V := Finset.univ.filter fun v =>
  v ≠ core ∧ v ≠ tip ∧ Odd (degree R v)

theorem count (edge : (rotationPrimalGraph R).Adj core tip) :
    (NativeCoreParity.oddOutside R core).card = (interior R core tip).card +
      (if Odd (degree R tip) then 1 else 0) := by
  let old := NativeCoreParity.oddOutside R core
  have erased : old.erase tip = interior R core tip := by
    ext v
    simp only [old, NativeCoreParity.oddOutside, interior, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  by_cases odd : Odd (degree R tip)
  · have member : tip ∈ old := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, edge.ne.symm, odd⟩
    have balance := Finset.card_erase_add_one member
    rw [erased] at balance
    simpa only [ite_eq_left odd] using balance.symm
  · have absent : tip ∉ old := fun member => odd (Finset.mem_filter.mp member).2.2
    have balance := congrArg Finset.card (Finset.erase_eq_of_notMem absent)
    rw [erased] at balance
    simpa only [ite_eq_right odd, Nat.add_zero] using balance.symm

theorem positive (geometry : Geometry R) (edge : (rotationPrimalGraph R).Adj core tip)
    (odd : Odd (degree R tip)) : 1 ≤ (interior R core tip).card := by
  have clique : (rotationPrimalGraph R).IsClique ({core, tip} : Finset V) := by
    intro a ha b hb different
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (different rfl).elim
    · exact edge
    · exact edge.symm
    · exact (different rfl).elim
  obtain ⟨v, outside, oddV⟩ := NativeOddPairExclusion.odd_outside_clique R geometry
    {core, tip} clique (Finset.card_le_two.trans (by decide)) tip odd
  have absent : v ≠ core ∧ v ≠ tip := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using outside
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, absent.1, absent.2, oddV⟩⟩

variable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (S : RotationSystem.{0, 0, 0} W F) (otherCore otherTip : W)

theorem paired (geometry : Geometry R) (otherGeometry : Geometry S)
    (edge : (rotationPrimalGraph R).Adj core tip)
    (otherEdge : (rotationPrimalGraph S).Adj otherCore otherTip) (budget : ℕ)
    (joint : (interior R core tip).card + (interior S otherCore otherTip).card +
      (if Odd (degree R tip + degree S otherTip) then 1 else 0) ≤ budget) :
    (NativeCoreParity.oddOutside R core).card ≤ budget ∧
      (NativeCoreParity.oddOutside S otherCore).card ≤ budget := by
  rw [count R core tip edge, count S otherCore otherTip otherEdge]
  by_cases leftOdd : Odd (degree R tip)
  · have leftPositive := positive R core tip geometry edge leftOdd
    by_cases rightOdd : Odd (degree S otherTip)
    · have rightPositive := positive S otherCore otherTip otherGeometry otherEdge rightOdd
      have evenSum : ¬ Odd (degree R tip + degree S otherTip) := by
        simp only [Nat.odd_iff] at leftOdd rightOdd ⊢
        omega
      simp only [ite_eq_left leftOdd, ite_eq_left rightOdd, ite_eq_right evenSum] at *
      omega
    · have oddSum : Odd (degree R tip + degree S otherTip) := by
        simp only [Nat.odd_iff] at leftOdd rightOdd ⊢
        omega
      simp only [ite_eq_left leftOdd, ite_eq_right rightOdd, ite_eq_left oddSum] at *
      omega
  · by_cases rightOdd : Odd (degree S otherTip)
    · have oddSum : Odd (degree R tip + degree S otherTip) := by
        simp only [Nat.odd_iff] at leftOdd rightOdd ⊢
        omega
      simp only [ite_eq_right leftOdd, ite_eq_left rightOdd, ite_eq_left oddSum] at *
      omega
    · simp only [ite_eq_right leftOdd, ite_eq_right rightOdd]
      split_ifs at joint <;> omega

end
end FourColor.ParallelCapOddBudget

namespace FourColor.NativeParallelJointOdd
open SimpleGraph Mettapedia.GraphTheory.FourColor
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

local notation "L" => labels R a b geometry side separates F
local notation "c" => core R a b geometry side separates F
local notation "h" => tip R a b geometry side separates F

theorem off_boundary (v : Orbit F.map.node) (notCore : v ≠ c) (notTip : v ≠ h) :
    L v ∉ boundary R a := by
  simp only [boundary, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · intro same
    exact notCore (labels_injective R a b geometry side separates F
      (same.trans (label_core R a b geometry side separates F).symm))
  · intro same
    exact notTip (labels_injective R a b geometry side separates F
      (same.trans (label_tip R a b geometry side separates F).symm))

variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "I" => ParallelCapOddBudget.interior S c h

theorem normalized_away (simple : NativeSimpleCore.Away R (R.vertOf a)) :
    NativeSimpleCore.Away S c := by
  let raw := NativeParallelCapGeometry.raw R a b side separates
  let point := NativeParallelCapGeometry.outer R a b side separates
  let rawCore := raw.vertOf point
  have rawAway : NativeSimpleCore.Away raw rawCore :=
    NativeSimpleMoves.face_side R (R.vertOf a) side point rawCore rfl simple
  apply NativeSimpleCore.transport raw S rawCore c
    (rawLabels R a b geometry side separates F) F.projection F.injective
  · exact NativeTriangularRealization.edge_projection F.toForm outer
  · intro d _
    rfl
  · intro v away same
    apply away
    apply (rawLabels R a b geometry side separates F).injective
    exact same.trans ((rawLabels R a b geometry side separates F).apply_symm_apply rawCore).symm
  · exact rawAway

include source target different in
theorem image_subset : (I).image L ⊆
    (NativeCoreParity.oddOutside R (R.vertOf a)).erase (R.vertOf (R.alpha a)) := by
  intro u member
  obtain ⟨v, inside, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨notCore, notTip, odd⟩ := (Finset.mem_filter.mp inside).2
  have off := off_boundary R a b geometry side separates F v notCore notTip
  have unchanged := NativeParallelCapFrame.unchanged R a b source target geometry side
    separates different F outer v off
  have oldOdd : Odd (degree R (L v)) := unchanged ▸ odd
  have notCoreLabel : L v ≠ R.vertOf a := by
    intro same
    exact off (Finset.mem_insert.mpr (Or.inl same))
  have notTipLabel : L v ≠ R.vertOf (R.alpha a) := by
    intro same
    exact off (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr same)))
  exact Finset.mem_erase.mpr ⟨notTipLabel, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, notCoreLabel, oldOdd⟩⟩

variable (N : NativeParallelCapGeometry.Form R a b (fun f => ¬ side f)
  (NativeParallelCapFrame.complement_cut R a b side separates))
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq
variable (other : N.Dart)

local notation "reverseCut" => NativeParallelCapFrame.complement_cut R a b side separates
local notation "M" => labels R a b geometry (fun f => ¬ side f) reverseCut N
local notation "c₂" => core R a b geometry (fun f => ¬ side f) reverseCut N
local notation "h₂" => tip R a b geometry (fun f => ¬ side f) reverseCut N
local notation "T" => NativeTriangularRealization.rotation N.toForm other
local notation "J" => ParallelCapOddBudget.interior T c₂ h₂

include source target different in
theorem joint_interior : (I).card + (J).card +
    (if Odd (degree R (R.vertOf (R.alpha a))) then 1 else 0) ≤
      (NativeCoreParity.oddOutside R (R.vertOf a)).card := by
  let left := (I).image L
  let right := (J).image M
  have apart : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro u first second
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp first
    obtain ⟨w, hw, same⟩ := Finset.mem_image.mp second
    have off := off_boundary R a b geometry side separates F v
      (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2.1
    have firstShore := NativeFaceSideShore.member R (boundary R a) side
      (rawLabels R a b geometry side separates F v)
    have secondShore := NativeFaceSideShore.member R (boundary R a) (fun f => ¬ side f)
      (rawLabels R a b geometry (fun f => ¬ side f) reverseCut N w)
    change L v ∈ NativeFaceShores.left R (boundary R a) side at firstShore
    change M w ∈ NativeFaceShores.left R (boundary R a) (fun f => ¬ side f) at secondShore
    have reverseShore : NativeFaceShores.left R (boundary R a) (fun f => ¬ side f) =
        NativeFaceShores.right R (boundary R a) side := by
      ext u
      simp only [NativeFaceShores.left, NativeFaceShores.right]
    rw [reverseShore] at secondShore
    rw [same] at secondShore
    have both := Finset.mem_inter.mpr ⟨firstShore, secondShore⟩
    rw [NativeFaceShores.intersection R geometry (boundary R a) (cut R a b) side
      (endpoints R a b source target) separates] at both
    exact off both
  have firstSubset := image_subset R a b source target geometry side separates different F outer
  have secondSubset := image_subset R a b source target geometry (fun f => ¬ side f)
    reverseCut different N other
  have total := Finset.card_le_card (Finset.union_subset firstSubset secondSubset)
  rw [Finset.card_union_of_disjoint apart,
    Finset.card_image_of_injective _ (labels_injective R a b geometry side separates F),
    Finset.card_image_of_injective _
      (labels_injective R a b geometry (fun f => ¬ side f) reverseCut N)] at total
  by_cases odd : Odd (degree R (R.vertOf (R.alpha a)))
  · have member : R.vertOf (R.alpha a) ∈ NativeCoreParity.oddOutside R (R.vertOf a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (R.no_self_loops a).symm, odd⟩
    have balance := Finset.card_erase_add_one member
    rw [ite_eq_left odd]
    omega
  · rw [ite_eq_right odd]
    exact total.trans (Finset.card_le_card (Finset.erase_subset _ _))

include source target different in
theorem paired_budgets :
    (NativeCoreParity.oddOutside S c).card ≤
        (NativeCoreParity.oddOutside R (R.vertOf a)).card ∧
      (NativeCoreParity.oddOutside T c₂).card ≤
        (NativeCoreParity.oddOutside R (R.vertOf a)).card := by
  have balance : degree S h + degree T h₂ = degree R (R.vertOf (R.alpha a)) := by
    rw [degree_count R a b geometry side separates different F outer h,
      degree_count R a b geometry (fun f => ¬ side f) reverseCut different N other h₂,
      label_tip, label_tip]
    exact complementary_count R side _
  apply ParallelCapOddBudget.paired S c h T c₂ h₂
    (NativeTriangularRealization.geometry F.toForm outer)
    (NativeTriangularRealization.geometry N.toForm other)
    (NativeParallelCapFrame.seam_edge R a b source target geometry side separates F outer)
    (NativeParallelCapFrame.seam_edge R a b source target geometry (fun f => ¬ side f)
      reverseCut N other)
  rw [balance]
  exact joint_interior R a b source target geometry side separates different F outer N other

include source target different N other in
theorem frame
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12) :
    (∀ v, v ≠ c → degree S v ≤ 6) ∧
    (∀ v, v ≠ c → ¬ (rotationPrimalGraph S).Adj c v → 5 ≤ degree S v) ∧
    (NativeCoreParity.oddOutside S c).card ≤ 12 ∧
    ∃ v, (rotationPrimalGraph S).Adj c v ∧ degree S v ≤ 4 := by
  have tipUpper : degree S h ≤ 4 := by
    apply NativeParallelCapFrame.seam_upper R a b source target geometry side separates
      different F outer h
    · rw [label_tip]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [label_tip]
      exact upper _ (R.no_self_loops a).symm
  have edge := NativeParallelCapFrame.seam_edge R a b source target geometry side separates F outer
  have originalAway (v : Orbit F.map.node) (away : v ≠ c) : L v ≠ R.vertOf a := by
    intro same
    exact away (labels_injective R a b geometry side separates F
      (same.trans (label_core R a b geometry side separates F).symm))
  have higher : ∀ v, v ≠ c → degree S v ≤ 6 := by
    intro v away
    by_cases atTip : v = h
    · rw [atTip]
      omega
    · rw [NativeParallelCapFrame.unchanged R a b source target geometry side separates
        different F outer v (off_boundary R a b geometry side separates F v away atTip)]
      exact upper _ (originalAway v away)
  refine ⟨higher, ?_, ?_, h, edge, tipUpper⟩
  · intro v away far
    have notTip : v ≠ h := fun same => far (same.symm ▸ edge)
    have oldFar : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (L v) := by
      intro adjacent
      apply far
      apply (NativeParallelCapFrame.adjacency R a b source target geometry side separates
        F outer c v).mpr
      rw [label_core]
      exact adjacent
    rw [NativeParallelCapFrame.unchanged R a b source target geometry side separates different
      F outer v (off_boundary R a b geometry side separates F v away notTip)]
    exact remote _ (originalAway v away) oldFar
  · exact ((paired_budgets R a b source target geometry side separates different F outer
      N other).1).trans odd

include source target geometry different N other in
theorem admitted
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (simple : NativeSimpleCore.Away R (R.vertOf a)) :
    (rotationPrimalGraph S).Colorable 4 ∨
      ∃ B : NativeTwoNormalization.Form S, NativeSimpleCore.Away B.map B.core ∧
        Nat.card B.map.D < Nat.card R.D := by
  have resource := frame R a b source target geometry side separates different F outer N other
    upper remote odd
  rcases NativeSimpleNormalization.normalize S c
      (NativeTriangularRealization.geometry F.toForm outer) resource.1 resource.2.1
      resource.2.2.1 resource.2.2.2
      (normalized_away R a b geometry side separates F outer simple) with solved | pending
  · exact Or.inl solved
  · obtain ⟨B, away⟩ := pending
    have first : Nat.card (S).D < Nat.card R.D := F.size_le.trans_lt
      (NativeParallelCapGeometry.strict_darts R a b source target geometry side separates)
    have rest : Nat.card B.map.D ≤ Nat.card (S).D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
    exact Or.inr ⟨B, away, rest.trans_lt first⟩

end
end FourColor.NativeParallelJointOdd
