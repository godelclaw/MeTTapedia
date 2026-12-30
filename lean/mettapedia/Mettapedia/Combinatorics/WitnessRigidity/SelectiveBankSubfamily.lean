import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSharp
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankInterface

/-!
# A small subfamily for arbitrary weighted successful answers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real
open scoped Classical

noncomputable section

variable {X Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {n : ℕ}

theorem finite_cover (hμ : Distribution μ) (S : Finset X) (P : X → Ω → Prop)
    (hc : S.card ≤ 2^n)
    (hs : ∀ x ∈ S, mean μ (fun ω => hit (¬ P x ω)) ≤ 5/6) :
    ∃ f : Fin (4*(n+1)) → Ω, ∀ x ∈ S, ∃ i, P x (f i) := by
  let J := Fin (4*(n+1))
  let v : J → Ω → ℝ := fun _ => μ
  have hv := PromiseDepth.law (ν := v) (fun _ => hμ)
  let score (f : J → Ω) (x : X) := ∏ i, hit (¬ P x (f i))
  have he (x : X) (hx : x ∈ S) :
      mean (PromiseDepth.product v) (fun f => score f x) ≤ (1/2:ℝ)^(n+1) := by
    have hh := product_mean v (fun _ => fun ω => hit (¬P x ω))
    unfold score
    rw [hh]
    have hn : 0 ≤ mean μ (fun ω => hit (¬ P x ω)) :=
      sum_nonneg fun ω _ => mul_nonneg (hμ.pos ω) (hit_nonneg _)
    simp only [v,J,prod_const,card_univ,Fintype.card_fin,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ hn (hs x hx) 4).trans (by norm_num)) _
  have ht := sum_le_sum he
  rw [← mean_sum (f := score),sum_const,nsmul_eq_mul] at ht
  have hub : (S.card:ℝ)*(1/2:ℝ)^(n+1) < 1 := by
    have hc' : (S.card:ℝ) ≤ 2^n := by exact_mod_cast hc
    apply (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (1/2:ℝ)^(n+1))).trans_lt
    rw [pow_succ,← mul_assoc,← mul_pow]
    norm_num
  obtain ⟨f,_,hf⟩ := mean_exists hv
    (fun f => ∑ x ∈ S, score f x)
  refine ⟨f,?_⟩
  intro x hx
  by_contra! h
  have hu : score f x = 1 := prod_eq_one fun i _ => hit_true (h i)
  have hl := single_le_sum (f := score f)
    (fun y _ => prod_nonneg (fun _ _ => hit_nonneg _)) hx
  rw [hu] at hl
  exact hub.not_ge ((hl.trans hf).trans ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
