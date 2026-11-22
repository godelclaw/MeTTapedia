import MettapediaFourColor.SingleSixOuterRow

/-!
# The extra tip neighbour is distinct from the complete outer row

A collision next to either end closes a three-step source star, violating
minimum degree five. A collision farther inside supplies seven distinct
actual neighbours, violating upper degree six. Together with row
injectivity, these arguments supply the entire distinct twelve-cycle.
-/
namespace FourColor.SingleSixOuterExtra

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness EulerianSphere
open Fin.NatCast Fin.CommRing
open SingleSixRimStars (A boundary extra)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ} (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = n + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (n + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := n) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri

include five six sphere low in
theorem end_separated (i : Fin (n + 5)) :
    SingleSixOuterRow.following rotation d cyclic arity tri i ≠
      SingleSixOuterRow.previous rotation d cyclic arity tri i := by
  let F := SingleSixOuterRow.passages rotation d cyclic arity tri five six sphere low
  have simple : NativeSimpleCore.Simple rotation.toRotationSystem := by
    intro a b source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  have lower (j : Fin (n + 5)) : 5 ≤ degree rotation.toRotationSystem (F.boundary j) := by
    rw [EulerianSimpleColouring.degree]
    exact low _
  exact OpenAnnulusPassages.passage_ends_distinct rotation.toRotationSystem F
    (EulerianSphere.ofSimple rotation sphere) simple lower i

private theorem minus_one_ne_zero (n : ℕ) : (-1 : Fin (n + 5)) ≠ 0 := by
  intro equal
  have value := congrArg Fin.val equal
  simp only [Fin.coe_neg_one,Fin.val_zero] at value
  omega

private theorem minus_two_val (n : ℕ) : (-2 : Fin (n + 5)).val = n + 3 := by
  have split : (-2 : Fin (n + 5)) = -1 - 1 := by ring
  rw [split,Fin.val_sub_one_of_ne_zero (minus_one_ne_zero n),Fin.coe_neg_one]
  omega

include five six sphere low in
theorem near_first : X ≠ B 1 := by
  have separated := end_separated rotation d cyclic arity tri five six sphere low (-1)
  have index : -(-1 : Fin (n + 5)) - 1 = 0 := by abel
  dsimp only [SingleSixOuterRow.following,SingleSixOuterRow.previous] at separated
  rw [index,SingleSixRimStars.previous_zero] at separated
  have next : SingleSixRimStars.next rotation d cyclic arity tri 0 = B 1 := by
    simp [SingleSixRimStars.next]
  rwa [next] at separated

include five six sphere low in
theorem near_last : X ≠ B (-2) := by
  have separated := end_separated rotation d cyclic arity tri five six sphere low 0
  dsimp only [SingleSixOuterRow.following,SingleSixOuterRow.previous] at separated
  simp only [neg_zero,zero_sub] at separated
  rw [SingleSixRimStars.next_last] at separated
  have previous : SingleSixRimStars.previous rotation d cyclic arity tri (-1) = B (-2) := by
    rw [SingleSixRimStars.previous,ite_eq_right (minus_one_ne_zero n)]
    congr 1
    ring
  rw [previous] at separated
  exact separated.symm

include five six sphere low degrees in
theorem middle (i : Fin (n + 5)) (left : 2 ≤ i.val) (right : i.val ≤ n + 2) : X ≠ B i := by
  intro same
  have nonzero : i ≠ 0 := by
    intro equal
    have value := congrArg Fin.val equal
    simp only [Fin.val_zero] at value
    omega
  have nonend : i ≠ -1 := by
    intro equal
    have value := congrArg Fin.val equal
    simp only [Fin.coe_neg_one] at value
    change i.val = n + 4 at value
    omega
  have subval : (i - 1).val = i.val - 1 := Fin.val_sub_one_of_ne_zero nonzero
  have addval : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 5)]
  let outIndex : Fin 4 → Fin (n + 5) := ![i - 1,i + 1,-1,0]
  let inIndex : Fin 3 → Fin (n + 5) := ![i,i + 1,0]
  have outInjective : Function.Injective outIndex := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      have value := congrArg Fin.val equal
      norm_num [outIndex,subval,addval,Fin.coe_neg_one] at value <;> omega
  have inInjective : Function.Injective inIndex := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      have value := congrArg Fin.val equal
      norm_num [inIndex,addval] at value <;> omega
  let value : Fin 4 ⊕ Fin 3 → V := Sum.elim (fun j => B (outIndex j))
    (fun j => A rotation d (n := n) (inIndex j))
  have injective : Function.Injective value := by
    rintro (a | a) (b | b) equal
    · exact congrArg Sum.inl (outInjective
        (SingleSixOuterRow.boundary_injective rotation d cyclic arity tri five six sphere low
          degrees equal))
    · exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low
        (outIndex a) (inIndex b) equal).elim
    · exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low
        (outIndex b) (inIndex a) equal.symm).elim
    · exact congrArg Sum.inr (inInjective
        (EvenWheelBoundaryReading.petal_injective rotation d cyclic arity equal))
  have adjacent (z : Fin 4 ⊕ Fin 3) : G.Adj X (value z) := by
    cases z with
    | inl j =>
      fin_cases j
      · change G.Adj X (B (i - 1))
        rw [same]
        simpa only [SingleSixRimStars.previous,ite_eq_right nonzero] using
          (SingleSixRimStars.after rotation d cyclic arity tri five six i).2.1
      · change G.Adj X (B (i + 1))
        rw [same]
        simpa only [SingleSixRimStars.next,ite_eq_right nonend] using
          (SingleSixRimStars.before rotation d cyclic arity tri five six i).1
      · change G.Adj X (B (-1))
        have edge := (SingleSixRimStars.before rotation d cyclic arity tri five six (-1)).1
        rw [SingleSixRimStars.next_last] at edge
        exact edge.symm
      · change G.Adj X (B 0)
        have edge := (SingleSixRimStars.after rotation d cyclic arity tri five six 0).2.1
        rw [SingleSixRimStars.previous_zero] at edge
        exact edge.symm
    | inr j =>
      fin_cases j
      · change G.Adj X (A rotation d (n := n) i)
        rw [same]
        exact (SingleSixRimStars.middle rotation d cyclic arity tri five six i).2.1
      · change G.Adj X (A rotation d (n := n) (i + 1))
        rw [same]
        exact (SingleSixRimStars.middle rotation d cyclic arity tri five six i).1
      · change G.Adj X (A rotation d (n := n) 0)
        have edge := (SingleSixRimStars.turn rotation d cyclic arity tri 0 4).adj
        rw [FiveRimAnnulus.source] at edge
        exact edge.symm
  let into : Fin 4 ⊕ Fin 3 → G.neighborSet X := fun z => ⟨value z,adjacent z⟩
  have count := Fintype.card_le_of_injective into
    (fun a b equal => injective (congrArg Subtype.val equal))
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    SimpleGraph.card_neighborSet_eq_degree] at count
  have profile := degrees X (SingleSixRimStars.extra_ne_hub rotation d cyclic arity tri six)
  rcases profile with atFive | atSix <;> omega

include five six sphere low degrees in
theorem distinct (i : Fin (n + 5)) : X ≠ B i := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ (2 ≤ i.val ∧ i.val ≤ n + 2) ∨
      i.val = n + 3 ∨ i.val = n + 4 := by omega
  rcases cases with zero | one | ⟨left,right⟩ | near | last
  · have same : i = 0 := Fin.ext zero
    subst i
    exact SingleSixRimStars.extra_ne_first rotation d cyclic arity tri six
  · have same : i = 1 := by apply Fin.ext; simpa using one
    subst i
    exact near_first rotation d cyclic arity tri five six sphere low
  · exact middle rotation d cyclic arity tri five six sphere low degrees i left right
  · have same : i = -2 := Fin.ext (near.trans (minus_two_val n).symm)
    subst i
    exact near_last rotation d cyclic arity tri five six sphere low
  · have same : i = -1 := Fin.ext (by simpa only [Fin.coe_neg_one] using last)
    subst i
    exact SingleSixRimStars.extra_ne_last rotation d cyclic arity tri five six

end
end FourColor.SingleSixOuterExtra
