import Mettapedia.Combinatorics.WitnessRigidity.NibbleMeans

/-!
# Independent marks and exact probabilities for arbitrary edge subsets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype X] [Fintype Y]

def tensor (μ : X → ℝ) (ν : Y → ℝ) (z : X × Y) := μ z.1 * ν z.2

theorem tensor_mean (μ : X → ℝ) (ν : Y → ℝ) (f : X × Y → ℝ) :
    mean (tensor μ ν) f = mean μ (fun i => mean ν (fun j => f (i,j))) := by
  simp only [mean,tensor,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem tensor_law {ν : Y → ℝ} (hm : CrossMass.Distribution μ)
    (hn : CrossMass.Distribution ν) : CrossMass.Distribution (tensor μ ν) := by
  refine ⟨fun i => mul_nonneg (hm.pos _) (hn.pos _),?_⟩
  simp only [Fintype.sum_prod_type,tensor,← mul_sum,hn.total,mul_one,hm.total]

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem coin_law (hp : 0 ≤ p) (hq : p ≤ 1) : CrossMass.Distribution (coin p) := by
  refine ⟨fun i => ?_,?_⟩
  · cases i <;> simp [coin,hp,hq]
  simp [coin]

variable [Fintype E]

def marks (E : Type) [Fintype E] (p : ℝ) := product (fun _ : E => coin p)

theorem marks_law (E : Type) [Fintype E] (hp : 0 ≤ p) (hq : p ≤ 1) :
    CrossMass.Distribution (marks E p) :=
  law fun _ => coin_law hp hq

theorem fixed_bits (A : Finset E) (p : ℝ) (b : Bool) :
    mean (marks E p) (fun u => hit (∀ e ∈ A, u e = b)) = coin p b ^ A.card := by
  let f (e : E) (i : Bool) := if e ∈ A then hit (i = b) else 1
  have he (u : E → Bool) : (∏ e, f e (u e)) = hit (∀ e ∈ A, u e = b) := by
    by_cases h : ∀ e ∈ A, u e = b
    · rw [hit_true h]
      apply prod_eq_one
      intro e _
      by_cases he : e ∈ A
      · simp [f,he,h e he]
      simp [f,he]
    rw [hit_false h]
    push Not at h
    obtain ⟨e,he,hu⟩ := h
    exact prod_eq_zero (mem_univ e) (by simp [f,he,hu,hit])
  have ht (e : E) : mean (coin p) (f e) = if e ∈ A then coin p b else 1 := by
    by_cases h : e ∈ A <;> cases b <;> simp [mean,f,h,coin,hit]
  have hh := product_mean (fun _ : E => coin p) f
  simp_rw [he,ht] at hh
  simpa [marks,← prod_filter] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
