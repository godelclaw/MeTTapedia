import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseLocal
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductRecords

/-!
# A product sample of independent sets on a bipartite graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

abbrev Coin := Fin 101
abbrev Stream (I : Type*) := I → Coin

def clear (S : Finset I) (x : Stream I) := ∀ j ∈ S, x j ≠ 0

def sample (G : I → I → Prop) (side : I → Bool) (x : Stream I) : Bits I :=
  fun i => if side i then decide (x i = 0) else decide (clear (nb G i) x)

theorem sample_left (hi : side i = true) (x : Stream I) :
    sample G side x i = true ↔ x i = 0 := by simp [sample,hi]

theorem sample_right (hi : side i = false) (x : Stream I) :
    sample G side x i = true ↔ clear (nb G i) x := by simp [sample,hi]

theorem sample_legal (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (x : Stream I) : Legal G (sample G side x) := by
  intro i j hg hi hj
  cases h : side i with
  | false =>
    have hh : side j = true := by have := ha i j hg; cases he : side j <;> simp_all
    exact (sample_right h x).mp hi j (mem_nb.mpr hg) ((sample_left hh x).mp hj)
  | true =>
    have hh : side j = false := by have := ha i j hg; cases he : side j <;> simp_all
    exact (sample_right hh x).mp hj i (mem_nb.mpr (hs _ _ hg)) ((sample_left h x).mp hi)

theorem coin_zero : (𝔼 u : Coin, hit (u = 0)) = 1/101 := by
  rw [Fintype.expect_eq_sum_div_card,sum_eq_single (0 : Coin)]
  · simp [Coin]
  · exact fun _ _ h => hit_false h
  · simp

theorem coin_nonzero : (𝔼 u : Coin, hit (u ≠ 0)) = 100/101 := by
  have he (u : Coin) : hit (u ≠ 0) = 1-hit (u = 0) := by
    by_cases h : u = 0 <;> simp [h]
  simp_rw [he]
  rw [expect_sub_distrib,Fintype.expect_const,coin_zero]
  norm_num

theorem clear_prob (S : Finset I) :
    (𝔼 x : Stream I, hit (clear S x)) = (100/101)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [clear]
  | @insert i S hi ih =>
    have he (x : Stream I) (u : Coin) : hit (clear (insert i S) (Function.update x i u)) =
        hit (u ≠ 0) * hit (clear S x) := by
      have hh : clear (insert i S) (Function.update x i u) ↔ u ≠ 0 ∧ clear S x := by
        unfold clear
        rw [forall_mem_insert,Function.update_self]
        refine and_congr_right (fun _ => forall_congr' (fun j => forall_congr' (fun hj => ?_)))
        rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
      rw [hh]
      by_cases h : u = 0 <;> by_cases hc : clear S x <;> simp [h,hc]
    rw [← ReadProduct.refresh (fun x => hit (clear (insert i S) x)) i]
    simp_rw [he,← expect_mul,coin_nonzero]
    rw [← mul_expect,ih,card_insert_of_notMem hi,pow_succ']

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
