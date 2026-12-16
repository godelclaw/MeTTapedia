import Mettapedia.Combinatorics.WitnessRigidity.Nonternary
import Mettapedia.Combinatorics.WitnessRigidity.RankSpectrum

/-!
# Signed spectra in characteristic three

Over every extension of the ternary field the same intermediate
weights occur. They are precisely the padded single-check weights.
No extension field contributes additional levels.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {K : Type*} [Field K] [DecidableEq K] {m w k : ℕ}

theorem modCheck_step (k : ℕ) (a : F) :
    weight (modCheck (k+1) a) = weight (modCheck k a) + weight (modCheck k (a-1)) := by
  have he := modCheck_formula (k+1) a
  have h₀ := modCheck_formula k a
  have h₁ := modCheck_formula k (a-1)
  have hc := contrast_step (2 - (a + (k:F))) 1 (by decide)
  rw [Nat.cast_add,Nat.cast_one,pow_succ,pow_succ,
    show 2-(a+((k:F)+1)) = 2-(a+k)-1 by ring] at he
  rw [show 2-(a-1+(k:F)) = 2-(a+k)+1 by ring] at h₁
  rw [← Int.ofNat_inj, Int.natCast_add]
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  linear_combination he - h₀ - h₁ - (-1:ℤ)^k * hc

/-- Each of the two new latent bits resolves one of the two possible
values on a double. -/
theorem walk_ternary (hc : (3:K) = 0) (k : ℕ) :
    walk (0:K) k + weight (modCheck (k+2) 0) = 2*2^k ∧
    walk (1:K) k + weight (modCheck (k+2) 2) = 2*2^k ∧
    walk (-1:K) k + weight (modCheck (k+2) 1) = 2*2^k := by
  have h₁ : (1:K)+1 = -1 := by linear_combination hc
  have hn : (-1:K) ≠ 1 := by
    intro he
    have hu : (1:K) = 0 := by linear_combination hc + he
    exact one_ne_zero hu
  induction k with
  | zero =>
    simp [walk_zero,good,hn,modCheck_weight]
    decide
  | succ k ih =>
    rw [show k+1+2 = k+2+1 by omega,walk_add,walk_add,walk_add,zero_add,h₁,neg_add_cancel,
      modCheck_step (k+2) 0,modCheck_step (k+2) 2,modCheck_step (k+2) 1,show (0:F)-1 = 2 by decide,
      show (2:F)-1 = 1 by decide,sub_self,pow_succ]
    omega

theorem walk_outside (hc : (3:K) = 0) (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1)
    (hn : a ≠ -1) (k : ℕ) : walk a k = 0 := by
  induction k generalizing a with
  | zero => simp [walk_zero,good,h₀,h₁]
  | succ k ih =>
    rw [walk_add,ih a h₀ h₁ hn,zero_add]
    refine ih _ (fun e => hn (by linear_combination e))
      (fun e => h₀ (by linear_combination e)) (fun e => h₁ (by linear_combination e - hc))

theorem WalkWeight.check (h : WalkWeight K m w) (hc : (3:K) = 0)
    (lo : 2^m < w) (hi : 2*w < 3*2^m) : CheckWeight m w := by
  obtain ⟨k,a,hk,he⟩ := h
  obtain ⟨hl,hu⟩ := walk_limits a hk lo hi he
  have hp := Nat.two_pow_pos k
  have h₂ : 2 ≤ k := by
    by_contra! h
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> norm_num at hl hu <;> omega
  obtain ⟨b,hb⟩ : ∃ b : F, walk a k + weight (modCheck (k+2) b) = 2*2^k := by
    obtain ⟨e₀,e₁,en⟩ := walk_ternary hc k
    by_cases h₀ : a = 0
    · exact ⟨0,h₀.symm ▸ e₀⟩
    by_cases h₁ : a = 1
    · exact ⟨2,h₁.symm ▸ e₁⟩
    by_cases hn : a = -1
    · exact ⟨1,hn.symm ▸ en⟩
    rw [walk_outside hc _ h₀ h₁ hn] at hl
    omega
  refine ⟨k+2,b,by omega,by omega,?_⟩
  apply Nat.add_left_cancel (n := 2^(m-k)*walk a k)
  rw [he,Nat.add_sub_add_right,mul_comm (weight _),← mul_add,hb,mul_left_comm,
    ← pow_add,Nat.sub_add_cancel hk]

theorem CheckWeight.walk (h : CheckWeight m w) (hc : (3:K) = 0) : WalkWeight K m w := by
  obtain ⟨u,b,h₄,hu,rfl⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k, u = k+2 := ⟨u-2,by omega⟩
  obtain ⟨a,ha⟩ : ∃ a : K, WitnessRigidity.walk a k + weight (modCheck (k+2) b) = 2*2^k := by
    obtain ⟨e₀,e₁,en⟩ := walk_ternary hc k
    rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 by decide) b with rfl|rfl|rfl
    · exact ⟨0,e₀⟩
    · exact ⟨-1,en⟩
    · exact ⟨1,e₁⟩
  refine ⟨k,a,by omega,?_⟩
  rw [Nat.add_sub_add_right,mul_comm (weight _),← mul_add,ha,mul_left_comm,
    ← pow_add,Nat.sub_add_cancel (by omega : k ≤ m)]

theorem ternary_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hc : (3:K) = 0) (hn : Fintype.card ι = d+m)
    (hd : 0 < d) (lo : 2^m < w) (hi : 2*w < 3*2^m) :
    (∃ f : Finset ι → K, DegreeLE f d ∧ weight f = w) ↔ CheckWeight m w := by
  rw [signed_spectrum K hn hd lo hi]
  exact ⟨fun h => h.check hc lo hi,fun h => h.walk hc⟩

end Mettapedia.Combinatorics.WitnessRigidity
