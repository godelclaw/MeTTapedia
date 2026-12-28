import Mettapedia.Combinatorics.WitnessRigidity.CrossMassBound

/-!
# Pushing arbitrary input weights onto local transcript pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

variable [Fintype A] [Fintype B]
variable {M : A → B → ℝ} {E : A → B → Prop}
variable {P : A → B → ℝ} {μ : A → ℝ} {ν : B → ℝ} {q : A → B → ℝ}
variable {X : Type*} [Fintype X] {p : X → A} {s : X → B} {w : X → ℝ}

def joint (p : X → A) (s : X → B) (w : X → ℝ) (a : A) (b : B) :=
  ∑ x, if p x = a ∧ s x = b then w x else 0

def Cross (E : A → B → Prop) (p : X → A) (s : X → B) (x y : X) :=
  E (p x) (s y) ∧ E (p y) (s x)

theorem push (p : X → A) (s : X → B) (w : X → ℝ) (f : A → B → ℝ) :
    ∑ a, ∑ b, joint p s w a b * f a b = ∑ x, w x * f (p x) (s x) := by
  unfold joint
  simp only [sum_mul]
  have he (a : A) : (∑ b, ∑ x, (if p x = a ∧ s x = b then w x else 0) * f a b) =
      ∑ x, if p x = a then w x * f a (s x) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases h : p x = a <;> simp [h,ite_mul]
  simp_rw [he]
  rw [sum_comm]
  simp

theorem mass_joint (p : X → A) (s : X → B) (w : X → ℝ) :
    mass (joint p s w) = ∑ x, w x := by
  simpa [mass] using push p s w (fun _ _ => 1)

omit [Fintype A] [Fintype B] in
theorem origin {a : A} {b : B} (h : joint p s w a b ≠ 0) :
    ∃ x, p x = a ∧ s x = b ∧ w x ≠ 0 := by
  by_contra! hn
  apply h
  apply sum_eq_zero
  intro x _
  split
  · next hx => exact hn _ hx.1 hx.2
  · rfl

omit [Fintype A] [Fintype B] in
theorem law (hw : ∀ x, 0 ≤ w x) (he : ∀ x, w x ≠ 0 → E (p x) (s x)) :
    Law E (joint p s w) where
  pos _ _ := sum_nonneg fun x _ => by split; exact hw _; exact le_rfl
  supported _ _ h := by
    obtain ⟨x,rfl,rfl,hx⟩ := origin h
    exact he _ hx

theorem peer (E : A → B → Prop) (p : X → A) (s : X → B) (w : X → ℝ) (x : X) :
    partner E (joint p s w) (p x) (s x) = ∑ y, if Cross E p s x y then w y else 0 := by
  have h := push p s w (fun a b => if E (p x) b ∧ E a (s x) then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  refine h.trans (sum_congr rfl fun y _ => ?_)
  by_cases hh : E (p x) (s y) ∧ E (p y) (s x) <;> simp only [Cross,hh,ite_false]

theorem joint_cube {C L : ℝ} (hw : ∀ x, 0 ≤ w x) (he : ∀ x, w x ≠ 0 → E (p x) (s x))
    (hu : Distribution μ) (hv : Distribution ν) (hc : 0 < C) (hL : 0 ≤ L)
    (hh : ∀ a b, joint p s w a b ≤ C * (μ a * ν b))
    (hs : ∀ x, w x ≠ 0 → (∑ y, if Cross E p s x y then w y else 0) ≤ L) :
    (∑ x, w x) ^ 3 ≤ C ^ 2 * L := by
  rw [← mass_joint p s w]
  apply (law hw he).cube hu hv hc hL hh
  intro a b hab
  obtain ⟨x,rfl,rfl,hx⟩ := origin hab
  rw [peer]
  exact hs _ hx

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
