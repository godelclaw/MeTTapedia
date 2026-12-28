import Mettapedia.Combinatorics.WitnessRigidity.CrossReadSplice

/-!
# From support prices to joint density with an input-dependent partner test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

/-- Only supported inputs have to follow the specified transcripts. -/
structure Slice (edge : I → I → Prop) (L : Reader I A) (R : Reader I B)
    (E : A → B → Prop) (p : Bits I → A) (s : Bits I → B) (w : Bits I → ℝ) : Prop
    extends Sound edge L R E where
  pos : ∀ x, 0 ≤ w x
  active : ∀ x, w x ≠ 0 → E (p x) (s x)
  follow : ∀ x, w x ≠ 0 → Paired L R p s x

def Costed [Fintype I] [Fintype A] [Fintype B] (p : Bits I → A) (s : Bits I → B)
    (w : Bits I → ℝ) (C : ℝ) :=
  0 < C ∧ ∃ μ ν, Distribution μ ∧ Distribution ν ∧
    ∀ a b, joint p s w a b ≤ C * (μ a * ν b)

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable [Fintype I] [Fintype A] [Fintype B] {C : ℝ}

def Partners (E : A → B → Prop) (p : Bits I → A) (s : Bits I → B)
    (w : Bits I → ℝ) (x y : Bits I) := w y ≠ 0 ∧ Cross E p s x y

theorem Slice.density {D : ℝ} (h : Slice edge L R E p s w)
    (hc : Costed p s w C) (hD : 0 ≤ D)
    (h₀ : ∀ x, w x ≠ 0 → ∃ f : Bits I → ℝ, (∀ y, 0 ≤ f y) ∧
      (∀ y, Partners E p s w x y → w y ≤ f y) ∧ (∑ y, f y) ≤ D) :
    (∑ x, w x)^3 ≤ C ^ 2 * D := by
  obtain ⟨hp,μ,ν,hu,hv,hh⟩ := hc
  apply joint_cube h.pos h.active hu hv hp hD hh
  intro x hx
  obtain ⟨f,hf,hs,hd⟩ := h₀ x hx
  refine le_trans (sum_le_sum (fun y _ => ?_)) hd
  split
  · next hy =>
    by_cases hw : w y = 0
    · simpa only [hw] using hf y
    · exact hs y ⟨hw,hy⟩
  · exact hf y

variable {J : Type*} [Fintype J] {u v c : Bits I → J → I}

def count (u v : J → I) (y : Bits I) := (univ.filter (Hits u v y)).card

theorem Slice.stars {D q : ℝ} {r : ℕ} {m : Bits I → ℝ}
    (h : Slice edge L R E p s w) (hc : Costed p s w C)
    (hs : ∀ x, w x ≠ 0 → Function.Injective (c x) ∧
      ∀ j, SkippedStar edge L R (p x) (s x) (u x j) (v x j) (c x j))
    (hr : ∀ x, w x ≠ 0 → (Overlaps L R (p x) (s x)).card ≤ r)
    (hq : 0 < q) (hl : q ≤ 1) (hm : ∀ x, w x ≤ m x)
    (hD : 0 ≤ D) (ht : ∀ x, w x ≠ 0 → (∑ y, m y * q ^ count (u x) (v x) y) ≤ D) :
    (∑ x, w x)^3 * q ^ r ≤ C ^ 2 * D := by
  rw [← le_div_iff₀ (by positivity : 0 < q ^ r),mul_div_assoc]
  apply h.density hc (by positivity)
  intro x hx
  refine ⟨fun y => m y * q ^ count (u x) (v x) y / q ^ r,fun y => ?_,?_,?_⟩
  · have hh := (h.pos y).trans (hm y)
    positivity
  · intro y hy
    have hu := (charge h.toSound hy.2 (h.follow y hy.1) (hs x hx).1
      (hs x hx).2).trans (hr y hy.1)
    rw [le_div_iff₀ (by positivity : 0 < q ^ r)]
    exact mul_le_mul (hm y) (pow_le_pow_of_le_one hq.le hl hu)
      (by positivity) ((h.pos y).trans (hm y))
  · simp only [div_eq_mul_inv,← sum_mul]
    exact mul_le_mul_of_nonneg_right (ht x hx) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
