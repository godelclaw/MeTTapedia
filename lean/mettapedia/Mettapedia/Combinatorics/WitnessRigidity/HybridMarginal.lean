import Mettapedia.Combinatorics.WitnessRigidity.HybridCoins

/-!
# Counting potential conflicts with endpoints drawn from independent samples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

def clash (p : I × I) (x z : Bits I) := x p.1 = true ∧ z p.2 = true

def event (G : I → I → Prop) (side : I → Bool) (p : I × I) (x : I → Coin × Coin) :=
  clash p (sample G side (fun i => (x i).1)) (sample G side (fun i => (x i).2))

def forward (G : I → I → Prop) (side : I → Bool) :=
  (arcs G).filter (fun p => side p.1 = true ∧ side p.2 = false)

theorem mem_forward {p : I × I} :
    p ∈ forward G side ↔ G p.1 p.2 ∧ side p.1 = true ∧ side p.2 = false := by
  simp [forward]

theorem event_iff {p : I × I} (hp : p ∈ forward G side) (x : I → Coin × Coin) :
    event G side p x ↔ (x p.1).1 = 0 ∧ clear (nb G p.2) (fun i => (x i).2) := by
  obtain ⟨_,hl,hr⟩ := mem_forward.mp hp
  exact and_congr (sample_left hl _) (sample_right hr _)

theorem selected (i : I) : (𝔼 x : Stream I, hit (x i = 0)) = 1/101 := by
  rw [← ReadProduct.refresh (fun x : Stream I => hit (x i = 0)) i]
  simp_rw [Function.update_self,coin_zero]
  exact Fintype.expect_const _

theorem event_prob {p : I × I} (hp : p ∈ forward G side) :
    (𝔼 x, hit (event G side p x)) = (1/101)*(100/101)^(nb G p.2).card := by
  rw [ReadProduct.twin_expect]
  have he (x z : Stream I) : hit (event G side p (twin x z)) =
      hit (x p.1 = 0) * hit (clear (nb G p.2) z) := by
    rw [event_iff hp]
    change hit (x p.1 = 0 ∧ clear (nb G p.2) z) = _
    by_cases h : x p.1 = 0 <;> simp [h]
  simp_rw [he,← mul_expect,clear_prob]
  rw [← expect_mul,selected]

theorem event_lower {p : I × I} (hp : p ∈ forward G side)
    (hd : ∀ i, (nb G i).card ≤ 100) :
    366 / 100000 ≤ 𝔼 x, hit (event G side p x) := by
  rw [event_prob hp]
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 100/101) (by norm_num) (hd p.2)
  exact (by norm_num : (366:ℝ)/100000 ≤ (1/101)*(100/101)^100).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem mean_lower (hf : F ⊆ forward G side) (hd : ∀ i, (nb G i).card ≤ 100)
    (hc : 4898 * Fintype.card I ≤ 100 * F.card) :
    179 / 1000 * (Fintype.card I : ℝ) ≤ 𝔼 x, ∑ p : ↥F, hit (event G side p.val x) := by
  rw [expect_sum_comm]
  have hh := sum_le_sum (s := (univ : Finset ↥F))
    (fun p _ => event_lower (hf p.property) hd)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hh
  have he : 4898 * (Fintype.card I : ℝ) ≤ 100 * F.card := by exact_mod_cast hc
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]) hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
