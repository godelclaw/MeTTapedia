import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateCharge

/-!
# Asymmetric bounds for certificates of acceptance and rejection

The numerator counts distinct coordinates. A witness description can
be long while using few coordinates.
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

def reject (P : (∀ i, A i) → Prop) (z : ∀ i, A i) := ¬ P z

omit [Fintype I] in
theorem complement (p : X → ℝ) (f : X → ∀ i, A i) (P : (∀ i, A i) → Prop) :
    mean p (bit (reject P) ∘ f) = (∑ x, p x) - mean p (bit P ∘ f) := by
  unfold mean
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : P (f x) <;> simp [bit,reject,h]

omit [Fintype I] in
theorem reverse_bias (hp : Law p) (hq : Law q) (f : X → ∀ i, A i)
    (g : Y → ∀ i, A i) (P : (∀ i, A i) → Prop) :
    bias q p g f (reject P) = bias p q f g P := by
  rw [bias,bias,complement,complement,hq.total,hp.total]
  ring

omit [Fintype I] in
theorem residual_sum (hp : Law p) (hq : Law q) (f : X → ∀ i, A i)
    (g : Y → ∀ i, A i) (P : (∀ i, A i) → Prop) :
    mean (rest p q f g) (bit P ∘ f) + mean (rest q p g f) (bit (reject P) ∘ g) =
      gap p q f g + bias p q f g P := by
  rw [complement,bias,cancel hp.nn hq.nn,gap_symm hp hq,gap]
  ring

theorem two_sided (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (hr : Bounded f g P r) (hs : Bounded g f (reject P) s) :
    ((Fintype.card I : ℝ) * (r + (s : ℝ)) - r * (s : ℝ)) * bias p q f g P ≤
      r * (s : ℝ) * gap p q f g := by
  have ha := one_sided hp hq h hr
  have hb := one_sided hq hp (fun i => (h i).symm) hs
  rw [reverse_bias hp hq] at hb
  have he := residual_sum hp hq f g P
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) r),
    congrArg (fun t => (r : ℝ) * s * t) he]

theorem same_size (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (hr : Bounded f g P r) (hs : Bounded g f (reject P) r) :
    (2 * (Fintype.card I : ℝ) - r) * bias p q f g P ≤ r * gap p q f g := by
  have ha := one_sided hp hq h hr
  have hb := one_sided hq hp (fun i => (h i).symm) hs
  rw [reverse_bias hp hq] at hb
  have he := residual_sum hp hq f g P
  linarith only [ha,hb,congrArg (fun t => (r : ℝ) * t) he]

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
