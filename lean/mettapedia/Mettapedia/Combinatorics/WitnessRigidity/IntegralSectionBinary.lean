import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionUniform

/-!
# The exact optimum for two letters at every denominator
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

theorem distribute {N k : ℕ} (h : (k-1) * (Fintype.card A) ^ Fintype.card V ≤ N)
    (hu : N ≤ k * (Fintype.card A) ^ Fintype.card V) (hk : 0 < k) :
    ∃ m : (V → A) → ℕ, total m = N ∧ ∀ d, m d ≤ k := by
  let M := (Fintype.card A) ^ Fintype.card V
  have he : (k-1) * M = k * M - M := by rw [Nat.sub_mul,one_mul]
  have hs : N - (k-1) * M ≤ (univ : Finset (V → A)).card := by
    rw [card_univ,Fintype.card_fun]
    change N - (k-1) * M ≤ M
    change N ≤ k * M at hu
    omega
  obtain ⟨s,_,ht⟩ := exists_subset_card_eq hs
  refine ⟨fun d => k-1 + (if d ∈ s then 1 else 0),?_,fun d => ?_⟩
  · have hf : univ.filter (fun d => d ∈ s) = s := by ext; simp
    rw [total,← Nat.cast_sum,sum_add_distrib,← sum_filter,hf,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,ht,card_univ,Fintype.card_fun,mul_comm _ (k - 1)]
    rw [Nat.add_sub_of_le h]
  · change k - 1 + (if d ∈ s then 1 else 0) ≤ k
    split <;> omega

theorem binary [Nonempty V] (d : V → A) (ha : Fintype.card A = 2)
    {N k : ℕ} (h : (k-1) * 2 ^ Fintype.card V < N)
    (hu : N ≤ k * 2 ^ Fintype.card V) :
    Best V A N ((N : ℤ) + slope (Fintype.card V) * k) := by
  have hk : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at hu
    omega
  obtain ⟨m,he,hm⟩ := distribute (V := V) (A := A) (N := N) (k := k)
    (by rw [ha]; exact h.le) (by rwa [ha]) hk
  rw [← he]
  apply certificate m d
  · intro a
    rw [load_filter]
    obtain ⟨u,hu⟩ := card_eq_one.mp ((opp_count a).trans (by rw [ha]; simp))
    rw [hu,sum_singleton]
    exact Nat.cast_le.mpr (hm u)
  · rw [he,ha,show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]
    simp only [show (2 : ℕ) - 1 = 1 by decide,one_pow,Nat.cast_one,mul_one]
    exact_mod_cast h

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
