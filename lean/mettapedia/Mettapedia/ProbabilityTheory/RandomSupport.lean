import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coverage estimates for random finite supports

Weight subsets of a finite index set by products of nonnegative
activities. If no index can cover two of the required coordinates,
the cost of covering them all is bounded by the product of the
individual hit probabilities. A second estimate propagates coverage
through thresholds on disjoint bundles of coordinates.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Mettapedia.ProbabilityTheory.RandomSupport

variable {ι X : Type*} [DecidableEq ι] [DecidableEq X]

/-- The weighted mass of configurations covering every requested slot. -/
def mass (P : Finset ι) (D : ι → Finset X) (w : ι → ℝ) (S : Finset X) :=
  ∑ A ∈ P.powerset with S ⊆ A.biUnion D, ∏ p ∈ A, w p

variable {D : ι → Finset X} {w : ι → ℝ} {S : Finset X} {P : Finset ι}

omit [DecidableEq ι] in
lemma mass_nonneg (hw : ∀ i, 0 ≤ w i) :
    0 ≤ mass P D w S := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

omit [DecidableEq ι] in
lemma mass_empty (P : Finset ι) (D : ι → Finset X) (w : ι → ℝ) :
    mass P D w ∅ = ∏ p ∈ P, (1 + w p) := by
  simp [mass,prod_one_add]

private lemma mass_union {B : Finset ι} (hd : Disjoint B P)
    (hu : ∀ p ∈ B, ∀ i ∈ S, i ∉ D p) :
    mass (B ∪ P) D w S = (∏ p ∈ B, (1 + w p)) * mass P D w S := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    obtain ⟨hn,hb⟩ := disjoint_insert_left.mp hd
    have hu' := ih hb (fun _ hi => hu _ (mem_insert_of_mem hi))
    have ht : p ∉ B ∪ P := by simp [hp,hn]
    have he (A : Finset ι) : S ⊆ (insert p A).biUnion D ↔ S ⊆ A.biUnion D := by
      rw [biUnion_insert]
      refine ⟨fun h i hi => (mem_union.mp (h hi)).resolve_left ?_,fun h => h.trans subset_union_right⟩
      exact hu p (mem_insert_self _ _) i hi
    rw [insert_union,prod_insert hp,mul_assoc,← hu',one_add_mul]
    unfold mass
    rw [sum_filter,sum_powerset_insert ht,sum_filter,mul_sum]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    have ha : p ∉ A := notMem_mono (mem_powerset.mp hA) ht
    simp only [he,prod_insert ha,mul_ite,mul_zero]

omit [DecidableEq ι] in
private lemma mass_insert (P : Finset ι) (D : ι → Finset X) (w : ι → ℝ)
    (i : X) (S : Finset X) :
    mass (P.filter (fun p => i ∉ D p)) D w S + mass P D w (insert i S) = mass P D w S := by
  let T := P.powerset.filter fun A => S ⊆ A.biUnion D
  have he : T.filter (fun A => i ∉ A.biUnion D) =
      (P.filter (fun p => i ∉ D p)).powerset.filter (fun A => S ⊆ A.biUnion D) := by
    ext A
    simp only [T,mem_filter,mem_powerset,mem_biUnion,subset_iff]
    grind
  have hf : T.filter (fun A => ¬ i ∉ A.biUnion D) =
      P.powerset.filter (fun A => insert i S ⊆ A.biUnion D) := by
    ext A
    simp only [T,mem_filter,insert_subset_iff]
    grind
  unfold mass
  rw [← he,← hf]
  exact sum_filter_add_sum_filter_not T (fun A => i ∉ A.biUnion D) _


/-- No shared factor between two desired hits. The local estimate
bounds the probability of missing a single requested slot from below. -/
theorem mass_le {r : ℝ} (hw : ∀ p, 0 ≤ w p) (hr : 0 ≤ r)
    (ht : ∀ p ∈ P, ∀ i ∈ S, ∀ j ∈ S, i ∈ D p → j ∈ D p → i = j)
    (hp : ∀ i ∈ S, (1-r) * (∏ p ∈ P with i ∈ D p, (1 + w p)) ≤ 1) :
    mass P D w S ≤ r ^ S.card * ∏ p ∈ P, (1 + w p) := by
  induction S using Finset.induction_on with
  | empty => simp [mass_empty]
  | @insert i S hi ih =>
    let B := P.filter (fun p => i ∈ D p)
    let A := P.filter (fun p => i ∉ D p)
    have hd : Disjoint B A := disjoint_left.mpr fun _ h h' =>
      (mem_filter.mp h').2 (mem_filter.mp h).2
    have hu : ∀ p ∈ B, ∀ j ∈ S, j ∉ D p := by
      intro p h j hj h'
      have he := ht p (mem_filter.mp h).1 i (mem_insert_self _ _)
        j (mem_insert_of_mem hj) (mem_filter.mp h).2 h'
      exact hi (he ▸ hj)
    have hm := mass_union (w := w) hd hu
    rw [show B ∪ A = P from filter_union_filter_not_eq _ _] at hm
    have ha := mul_le_mul_of_nonneg_right (hp i (mem_insert_self _ _))
      (mass_nonneg (D := D) (P := A) (S := S) hw)
    change (1-r) * (∏ p ∈ B, (1 + w p)) * mass A D w S ≤ 1 * mass A D w S at ha
    rw [mul_assoc,← hm,one_mul] at ha
    have hb : mass A D w S + mass P D w (insert i S) = mass P D w S := mass_insert ..
    have hc : mass P D w (insert i S) ≤ r * mass P D w S := by linarith
    have hi' := ih (fun p h x hx y hy => ht p h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (fun x hx => hp x (mem_insert_of_mem hx))
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hi' hr)

variable {Y : Type*} [DecidableEq Y] {G : Y → Finset X} {E : ι → Finset Y}
  {T : Finset Y} {k d : ℕ}

omit [DecidableEq ι] in
private lemma certificates (hd : Set.PairwiseDisjoint ↑T G)
    (hc : ∀ e ∈ T, (G e).card = d)
    (he : ∀ i ∈ P, ∀ e ∈ E i, k ≤ (G e ∩ D i).card) :
    ∃ B : Finset (Finset X), B.card ≤ (d.choose k)^T.card ∧
      (∀ U ∈ B, U ⊆ T.biUnion G ∧ U.card = k * T.card) ∧
      ∀ i ∈ P, T ⊆ E i → ∃ U ∈ B, U ⊆ D i := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{∅},by simp,by simp,fun _ _ _ => ⟨∅,by simp,empty_subset _⟩⟩
  | @insert e T h ih =>
    obtain ⟨B,hB,hU,hi⟩ := ih (Set.Pairwise.mono (coe_subset.mpr (subset_insert e T)) hd)
      (fun l hl => hc _ (mem_insert_of_mem hl))
    let L := (G e).powersetCard k
    let join : Finset X × Finset X → Finset X := fun z => z.1 ∪ z.2
    refine ⟨(L ×ˢ B).image join,?_,?_,?_⟩
    · refine card_image_le.trans ?_
      rw [card_product,card_insert_of_notMem h,pow_succ']
      unfold L
      rw [card_powersetCard,hc _ (mem_insert_self _ _)]
      exact Nat.mul_le_mul_left _ hB
    · intro U hu
      obtain ⟨⟨u,v⟩,hz,rfl⟩ := mem_image.mp hu
      obtain ⟨hu,hv⟩ := mem_product.mp hz
      obtain ⟨us,uc⟩ := mem_powersetCard.mp hu
      obtain ⟨vs,vc⟩ := hU _ hv
      have hh : Disjoint (G e) (T.biUnion G) := by
        apply disjoint_left.mpr
        intro x hx hx'
        obtain ⟨l,hl,hx''⟩ := mem_biUnion.mp hx'
        exact disjoint_left.mp (hd (mem_insert_self _ _) (mem_insert_of_mem hl)
          (by rintro rfl; contradiction)) hx hx''
      change u ∪ v ⊆ _ ∧ (u ∪ v).card = _
      rw [biUnion_insert,card_union_of_disjoint (hh.mono us vs),uc,vc,card_insert_of_notMem h]
      exact ⟨union_subset_union us vs, by ring⟩
    · intro i hp ht
      obtain ⟨he',ht'⟩ := insert_subset_iff.mp ht
      obtain ⟨u,hu,hu'⟩ := exists_subset_card_eq (he i hp e he')
      obtain ⟨v,hv,hv'⟩ := hi i hp ht'
      exact ⟨u ∪ v,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨hu.trans inter_subset_left,hu'⟩,hv⟩,rfl⟩,union_subset (hu.trans inter_subset_right) hv'⟩

omit [DecidableEq ι] in
/-- Each occupied output slot must have at least k occupied inputs
in its own d-element bundle. Only joint coverage on the requested
bundles needs to be controlled. No independence is required. -/
theorem threshold {r C : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hd : Set.PairwiseDisjoint ↑T G) (hc : ∀ e ∈ T, (G e).card = d)
    (he : ∀ i ∈ P, ∀ e ∈ E i, k ≤ (G e ∩ D i).card)
    (h : ∀ U ⊆ T.biUnion G, (∑ i ∈ P with U ⊆ D i, w i) ≤ r^U.card * C) :
    (∑ i ∈ P with T ⊆ E i, w i) ≤ ((d.choose k : ℝ) * r^k)^T.card * C := by
  obtain ⟨B,hB,hU,hi⟩ := certificates hd hc he
  calc
    _ ≤ ∑ i ∈ P, ∑ U ∈ B, if U ⊆ D i then w i else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun i hp => ?_
      have hn (U : Finset X) (_ : U ∈ B) : 0 ≤ if U ⊆ D i then w i else 0 := by
        split
        · exact hw _ hp
        · exact le_rfl
      split
      next he' =>
        obtain ⟨U,hu,h'⟩ := hi i hp he'
        simpa only [h',ite_true] using single_le_sum hn hu
      next => exact sum_nonneg hn
    _ ≤ ∑ _U ∈ B, r^(k * T.card) * C := by
      rw [sum_comm]
      refine sum_le_sum fun U hu => ?_
      rw [← sum_filter,← (hU _ hu).2]
      exact h _ (hU _ hu).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow,← pow_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)

end Mettapedia.ProbabilityTheory.RandomSupport
