import Mathlib.Analysis.MeanInequalities
import Mettapedia.Combinatorics.WitnessRigidity.BitRestriction

/-!
# A cheap basis in a dense family of columns

Each subspace must miss at least t times its codimension in
columns that can be charged together. Among nonzero columns
one may extend a partial bill up to that size. The permitted
sets can for example be the independent sets of a partition
matroid. Contract a cheapest nonzero column, subtract its price
from the live columns, recurse and extend the returned bill.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V I K : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype I] {t : ℕ}

variable {allow : Finset I → Prop}

structure Dense (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (a : I → V) (allow : Finset I → Prop) (t : ℕ) : Prop where
  empty : allow ∅
  extend (W : Submodule K V) (S : Finset I) : allow S → (∀ i ∈ S, a i ∉ W) →
    ∃ T : Finset I, S ⊆ T ∧ allow T ∧ (∀ i ∈ T, a i ∉ W) ∧
      t * (finrank K V - finrank K W) ≤ #T

omit [Fintype I] in
theorem Dense.contract {a : I → V} (hi : Dense K a allow t) (U : Submodule K V) :
    Dense K (fun i => U.mkQ (a i)) allow t := by
  refine ⟨hi.empty,?_⟩
  intro W S hs hw
  have limit := hi.extend (W.comap U.mkQ) S hs hw
  have eq := Filtration.rank_nullity (W.comap U.mkQ) U.mkQ
  rw [Submodule.map_comap_eq_of_surjective U.mkQ_surjective,Submodule.ker_mkQ,
    inf_eq_right.mpr] at eq
  · have := U.finrank_quotient_add_finrank
    rw [show finrank K (V ⧸ U) - finrank K W =
        finrank K V - finrank K ↥(W.comap U.mkQ) by omega]
    exact limit
  intro v hv
  change U.mkQ v ∈ W
  rw [show U.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hv]
  exact W.zero_mem

omit [Fintype I] [Module.Finite K V] in
theorem enough_columns {a : I → V} {T : Finset I}
    (gen : Submodule.span K (a '' (T : Set I)) = ⊤) :
    finrank K V ≤ #T := by
  classical
  have h := finrank_span_le_card (R := K) (a '' (T : Set I))
  rw [gen,finrank_top] at h
  exact h.trans (by simpa using card_image_le (s := T) (f := a))

omit [Fintype I] [Module.Finite K V] in
theorem span_quotient {a : I → V} {T : Finset I} {i : I} [DecidableEq I]
    (U : Submodule K V) (eq : U = Submodule.span K {a i})
    (gen : Submodule.span K ((fun i => U.mkQ (a i)) '' (T : Set I)) = ⊤) :
    Submodule.span K (a '' (↑(insert i T) : Set I)) = ⊤ := by
  rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,← eq,← Submodule.map_mkQ_eq_top,
    Submodule.map_span,Set.image_image]
  exact gen

theorem Dense.greedy {a : I → V} (hi : Dense K a allow t) (pos : 0 < t)
    (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) :
    ∃ B : Finset I, #B = finrank K V ∧ Submodule.span K (a '' (B : Set I)) = ⊤ ∧
      ∃ S : Finset I, allow S ∧ (∀ i ∈ S, a i ≠ 0) ∧
        (t : ℝ) * (∑ i ∈ B, w i) ≤ ∑ i ∈ S, w i := by
  classical
  induction hn : finrank K V using Nat.strong_induction_on generalizing V w with
  | h n ih =>
    by_cases zero : n = 0
    · refine ⟨∅,by simp [zero],Submodule.eq_top_of_finrank_eq ?_,?_⟩
      · simp [hn,zero]
      exact ⟨∅,hi.empty,by simp,by simp⟩
    let T := univ.filter (fun i => a i ≠ 0)
    have count : t*n ≤ #T := by
      obtain ⟨S,_,_,sub,l⟩ := hi.extend ⊥ ∅ hi.empty (by simp)
      have st : S ⊆ T := fun i h => mem_filter.mpr ⟨mem_univ _,sub i h⟩
      simpa [hn] using l.trans (card_le_card st)
    have live : T.Nonempty := card_pos.mp ((Nat.mul_pos pos (Nat.pos_of_ne_zero zero)).trans_le count)
    obtain ⟨i,m,cheap⟩ := T.exists_min_image w live
    let U := Submodule.span K {a i}
    have r : finrank K U = 1 := finrank_span_singleton (mem_filter.mp m).2
    have sz := U.finrank_quotient_add_finrank
    let q j := if j ∈ T then w j - w i else w j
    have ok (j) : 0 ≤ q j := by
      unfold q
      split
      · exact sub_nonneg.mpr (cheap _ ‹_›)
      exact nn j
    have lt : finrank K (V ⧸ U) < n := by omega
    obtain ⟨B,hB,gen,S,okS,nz,cost⟩ := ih _ lt (hi.contract U) q ok rfl
    have all := span_quotient (a := a) (i := i) U rfl gen
    have size : #(insert i B) = n := by
      have := enough_columns all
      have := card_insert_le i B
      omega
    have liveS : ∀ i ∈ S, a i ∉ (⊥ : Submodule K V) := by
      intro j m h
      exact nz j m (by rw [show a j = 0 from h,map_zero])
    obtain ⟨R,sub,allowR,liveR,many⟩ := hi.extend ⊥ S okS liveS
    simp [hn] at many
    refine ⟨insert i B,size,all,R,allowR,liveR,?_⟩
    have total : ∑ j ∈ R, q j = (∑ j ∈ R, w j) - #R * w i := by
      calc
        _ = ∑ j ∈ R, (w j - w i) := sum_congr rfl fun j mj =>
          by simp [q,T,show a j ≠ 0 from liveR _ mj]
        _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have bound : ∑ j ∈ insert i B, w j ≤ (∑ j ∈ B, q j) + n * w i := by
      have ni : i ∉ B := by intro h; rw [insert_eq_of_mem h] at size; omega
      rw [sum_insert ni]
      have le : ∑ j ∈ B, w j ≤ ∑ j ∈ B, (q j + w i) := by
        apply sum_le_sum
        intro j _
        unfold q
        split
        · exact (sub_add_cancel _ _).symm.le
        exact le_add_of_nonneg_right (nn _)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul] at le
      rw [show n = #B+1 by omega,Nat.cast_add,Nat.cast_one]
      linarith
    have le : (t:ℝ) * n ≤ (#R:ℝ) := by exact_mod_cast many
    have final := cost.trans (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => ok j)
    rw [total] at final
    refine (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg t)).trans ?_
    linarith [mul_le_mul_of_nonneg_right le (nn i)]

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
