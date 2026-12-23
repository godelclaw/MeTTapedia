import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentLocal

/-!
# Only joint covers can pay for a discrepancy of moments
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}

def contrast {Z : Type*} (p : X → ℝ) (q : Y → ℝ)
    (f : X → Z) (g : Y → Z) (u : Z → ℝ) := mean p (u ∘ f) - mean q (u ∘ g)

omit [DecidableEq I] in
theorem swap_mean {Z V : Type*} [Fintype V] (u : Z → Finset I → ℝ)
    (a : V → ℝ) (b : V → Z) :
      mean a ((fun z => top (u z)) ∘ b) = ∑ s, weight s * mean a (fun x => u (b x) s) := by
    simp only [mean,Function.comp_apply,top,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring

omit [DecidableEq I] in
theorem commute {Z : Type*} (p : X → ℝ) (q : Y → ℝ)
    (f : X → Z) (g : Y → Z) (u : Z → Finset I → ℝ) :
    contrast p q f g (fun z => top (u z)) =
      top (fun s => contrast p q f g (fun z => u z s)) := by
  rw [contrast,top]
  rw [swap_mean,swap_mean,← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by rw [contrast,mul_sub]; rfl

theorem identity (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (P : ℝ → ℝ) :
    contrast p q f g (P ∘ amount w) =
      contrast p q f g (fun z => top (P ∘ seen t w z)) := by
  rw [commute,top,sum_eq_single univ]
  · rw [normalized,one_mul]
    simp [Function.comp_def,seen_all]
  · intro s _ hs
    rw [contrast,show mean p ((fun z => (P ∘ seen t w z) s) ∘ f) =
      mean q ((fun z => (P ∘ seen t w z) s) ∘ g) from proper hp hq h ht hs P,sub_self,mul_zero]
  simp

theorem moment (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (k : ℕ) :
    contrast p q f g (fun z => amount w z ^ k) =
      contrast p q f g (fun z => covers t w z (Fin k)) := by
  have he := identity hp hq h ht (fun x => x ^ k)
  have hh (z) : covers t w z (Fin k) = top (fun s => seen t w z s ^ k) := by
    rw [← top_moment,Fintype.card_fin]
  simp_rw [hh]
  exact he

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
