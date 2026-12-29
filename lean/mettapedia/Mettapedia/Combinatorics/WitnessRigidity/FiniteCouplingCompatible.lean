import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingPassive

/-!
# One permutation attaining the assigned gains across all disjoint groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} {U : J → Finset I} {S T : Finset I} {i : I} {j : J}

variable [Fintype I] {N : Finset I}

def gain (S N : Finset I) (σ : Equiv.Perm (Word I)) :=
  𝔼 x, hit (count active N (σ x) = 0) * (count active S x : ℝ)

def floorGain (m : ℕ) : ℝ := 77637/100000 - 13055/1000000*(100-(m:ℝ))

theorem gain_le (hs : S ⊆ N) (σ : Equiv.Perm (Word I)) :
    gain S N σ ≤ gain N N σ := by
  refine expect_le_expect (fun x _ => mul_le_mul_of_nonneg_left ?_ (hit_nonneg _))
  exact_mod_cast (show count active S x ≤ count active N x from
    card_le_card (filter_subset_filter _ hs))

theorem enough_gain (hs : S ⊆ N) (hn : N.card ≤ 100) (σ : Equiv.Perm (Word I))
    (e : Equiv.Perm (Word ↥S)) (he : ∀ x, project S (σ x) = e (project S x))
    (ho : selected (fun x => count active univ x = 0)
      (fun x => count active univ x) e =
        min (S.card*rate) (S.card*rate-1+2*off^S.card)) :
    floorGain S.card ≤ gain S N σ.symm := by
  have hh : S.card ≤ 100 := (card_le_card hs).trans hn
  have hu := projected_loss (Nat.add_sub_of_le hh)
  have hz : 0 ≤ min (S.card*rate) (S.card*rate-1+2*off^S.card) := by
    rw [← ho]
    exact expect_nonneg (fun _ _ => mul_nonneg (hit_nonneg _) (Nat.cast_nonneg _))
  have hl := pow_le_pow_of_le_one off_pos.le off_le (Nat.sub_le_sub_right hn S.card)
  rw [Nat.cast_sub hh,Nat.cast_ofNat] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left hl hz).trans_eq ?_)
  rw [mul_comm,← ho,← group_mean hs σ e he]
  exact Fintype.expect_equiv σ _ _ (by intro x;simp)

theorem selected_same (u v : Fintype X) (P : X → Prop) (f : X → ℝ) (σ : Equiv.Perm X) :
    @selected X u P f σ = @selected X v P f σ := by rw [Subsingleton.elim u v]

theorem compatible {N : J → Finset I} (hu : Apart U)
    (hs : ∀ j, U j ⊆ N j) (hn : ∀ j, (N j).card ≤ 100) :
    ∃ σ : Equiv.Perm (Word I), (∀ i, (∀ j, i ∉ U j) → ∀ x, σ x i = x i) ∧
      ∀ j, floorGain (U j).card ≤ gain (N j) (N j) σ := by
  have he (j) := extract (S := (univ : Finset ↥(U j)))
    (by simpa only [card_univ,Fintype.card_coe] using (card_le_card (hs j)).trans (hn j))
  choose e ht using he
  obtain ⟨σ,hσ⟩ := glue hu e
  refine ⟨σ.symm,?_,fun j => (enough_gain (hs j) (hn j) σ (e j)
    (hσ.onPart j) (by
      have hh := ht j
      rw [card_univ,Fintype.card_coe] at hh
      exact (selected_same _ _ _ _ _).trans hh)).trans (gain_le (hs j) _)⟩
  intro i hi x
  have hh := hσ.outside i hi (σ.symm x)
  rw [Equiv.apply_symm_apply] at hh
  exact hh.symm

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
