import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateNecessary

/-!
# The probability of requiring each coordinate pays for the advantage
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]
variable {P : (∀ i, A i) → Prop} {r s : ℕ}

def bias (p : X → ℝ) (q : Y → ℝ) (f : X → ∀ i, A i) (g : Y → ∀ i, A i)
    (P : (∀ i, A i) → Prop) := mean p (bit P ∘ f) - mean q (bit P ∘ g)

theorem required_at (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (P : (∀ i, A i) → Prop) (i : I) :
    bias p q f g P ≤ mean (rest p q f g) (bit fun x => i ∈ necessary g P (f x)) := by
  obtain ⟨ρ,hρ,ha⟩ := residual_plan (f := f) (g := g) hp.nn hq.nn (omitAt i) (h i)
  rw [bias,cancel hp.nn hq.nn,← hρ.left,← hρ.right,← hρ.left,← mean_sub]
  refine sum_le_sum ?_
  rintro ⟨x,y⟩ _
  rcases (hρ.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ he.le
  by_cases hx : P (f x)
  · by_cases hy : P (g y)
    · simp [bit,hx,hy]
      split <;> norm_num
    have hh : i ∈ necessary g P (f x) := mem_filter.mpr
      ⟨mem_univ _,hx,y,hy,ha x y he⟩
    simp [bit,hx,hy,hh]
  simp [bit,hx,necessary,relevant]
  split <;> norm_num

theorem total_required (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (P : (∀ i, A i) → Prop) :
    Fintype.card I * bias p q f g P ≤
      mean (rest p q f g) (fun x => ((necessary g P (f x)).card : ℝ)) := by
  have he := sum_le_sum (s := univ) (fun i _ => required_at hp hq h P i)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  refine he.trans_eq ?_
  unfold mean
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [bit,mul_comm]

theorem one_sided (hp : Law p) (hq : Law q) (h : Deletions p q f g) (hc : Bounded f g P r) :
    Fintype.card I * bias p q f g P ≤ r * mean (rest p q f g) (bit P ∘ f) := by
  rw [← mean_scale]
  exact (total_required hp hq h P).trans (mean_mono (rest_nn hp.nn q f g) (count_le hc))

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
