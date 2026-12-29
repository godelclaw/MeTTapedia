import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingEdits

/-!
# A three-eighths conflict gap for arbitrary recombinations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}

variable [Fintype J] {owner : I → J}
variable {E : Finset (Word I)}

def expense : ℕ := 4000000000000000

theorem energy (he : 2*(right side).card = Fintype.card I) :
    ∑ i, (weight side i)^2 = 51005000*(Fintype.card I : ℝ) := by
  have hh : (univ.filter fun i => i ∉ right side) = (right side)ᶜ := by ext;simp
  have hc : 2*(right side)ᶜ.card = Fintype.card I := by rw [card_compl];omega
  have hh' : 2*(((right side)ᶜ.card) : ℝ) = Fintype.card I := by exact_mod_cast hc
  simp only [weight,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,hh,
    sum_const,nsmul_eq_mul]
  linarith only [hh']

theorem charge {u : ℝ} (hn : 37508/100000*(n:ℝ) ≤ u)
    (hu : 2*(max (u - 3/8*n) 0)^2 ≤ l * log 2 * (51005000*(n:ℝ))) :
    n ≤ expense * l := by
  by_cases he : n = 0
  · simp [he]
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero he
  have hh : (8:ℝ)/100000*n ≤ max (u-3/8*n) 0 := by
    exact le_trans (by linarith only [hn]) (le_max_left _ _)
  have hl := pow_le_pow_left₀ (by positivity) hh 2
  have hd : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht := mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ (l:ℝ)*(51005000*(n:ℝ)))
  have hb : (n:ℝ) ≤ 4000000000000000 * l := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hl,hu,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hp.le]
  unfold expense
  exact_mod_cast hb

theorem record_cost (hg : Host G side paint s) (hr : PercentRead.Rich G)
    (he : 2*(right side).card = Fintype.card I)
    (hu : ∀ j, (part owner univ j).card ≤ 100*s)
    (h : E.Nonempty) (hl : Fintype.card (Word I) ≤ 2^l * E.card)
    (ha : ∀ u : J → Word I, (∀ j, u j ∈ E) →
      Allowed G (assemble owner (fun j => draw G side (u j)))) :
    Fintype.card I ≤ expense * l := by
  obtain ⟨σ,hf,hs⟩ := donors hg hr he hu
  rw [← coupled_score hg.across σ hf] at hs
  have hm : Marginals (fun j x => σ j x) :=
    fun j f => Fintype.expect_equiv (σ j) _ _ (fun _ => rfl)
  have hp := (prices hg.sym hg.degree hg.across owner).transport hm h hl
    (fun u hh => (ha u hh).score_le hg.sym hg.across)
  rw [energy he] at hp
  exact charge hs hp

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
