import Mettapedia.Combinatorics.WitnessRigidity.CoverChoicePrices

/-!
# Shared negations and monotone phases

A monotone computation may use the original input and every available
negated bit. This order-theoretic presentation permits arbitrary reuse
and charges only shared NOT gates. The output may be a whole vector.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

/-- Monotonicity relative to the comparisons available at a gate. -/
def Respects [Preorder Y] (R : X → X → Prop) (q : X → Y) :=
  ∀ ⦃x y⦄, R x y → q x ≤ q y

/-- After adjoining the negated bit, a comparison must respect both
the old features and the new bit. -/
def refineBy (R : X → X → Prop) (test : X → Bool) (x y : X) :=
  R x y ∧ (!test x) ≤ (!test y)

theorem refine_iff {test : X → Bool} (mono : Respects R test) (x y : X) :
    refineBy R test x y ↔ R x y ∧ test x = test y := by
  constructor
  · rintro ⟨le, neg⟩
    have := mono le
    exact ⟨le, le_antisymm this (by cases hx : test x <;> cases hy : test y <;>
      simp_all)⟩
  · rintro ⟨le, eq⟩
    exact ⟨le, by rw [eq]⟩

/-- Monotone computation with at most k shared negations. A constant
test can consume an unused slot. -/
def Gates [Preorder Y] : ℕ → (X → X → Prop) → (X → Y) → Prop
  | 0, R, q => Respects R q
  | k+1, R, q => ∃ test, Respects R test ∧ Gates k (refineBy R test) q

/-- A monotone index with a monotone output on each fibre. -/
def Phases [Preorder Y] (R : X → X → Prop) (q : X → Y) (g : ℕ) :=
  ∃ a : X → ℕ, (∀ x, a x < g) ∧
    ∀ ⦃x y⦄, R x y → a x ≤ a y ∧ (a x = a y → q x ≤ q y)

variable [Preorder Y] {q : X → Y}

theorem Gates.phases (h : Gates k R q) : Phases R q (2^k) := by
  induction k generalizing R with
  | zero =>
    rw [Gates] at h
    exact ⟨fun _ => 0, fun _ => by simp, fun _ _ le => ⟨le_rfl, fun _ => h le⟩⟩
  | succ k ih =>
    rw [Gates] at h
    obtain ⟨test, ht, rest⟩ := h
    obtain ⟨a, ha, mono⟩ := ih rest
    refine ⟨fun x => a x + if test x then 2^k else 0, fun x => ?_, fun x y le => ?_⟩
    · have := ha x
      rw [pow_succ]
      dsimp only
      split <;> omega
    · by_cases eq : test x = test y
      · obtain ⟨inc, out⟩ := mono ((refine_iff ht x y).mpr ⟨le, eq⟩)
        dsimp only
        rw [eq]
        exact ⟨Nat.add_le_add_right inc _, fun e => out (Nat.add_right_cancel e)⟩
      have := Bool.le_iff_imp.mp (ht le)
      have hx : test x = false := by cases h1 : test x <;> cases h2 : test y <;> simp_all
      have hy : test y = true := by cases h2 : test y <;> simp_all
      have lt := ha x
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte]
      omega

theorem Phases.gates (h : Phases R q (2^k)) : Gates k R q := by
  induction k generalizing R with
  | zero =>
    obtain ⟨a, ha, mono⟩ := h
    rw [Gates]
    intro x y le
    exact (mono le).2 (by have := ha x; have := ha y; simp_all)
  | succ k ih =>
    obtain ⟨a, ha, mono⟩ := h
    let test := fun x => decide (2^k ≤ a x)
    have ht : Respects R test := by
      intro x y le
      have := (mono le).1
      simp only [test, Bool.le_iff_imp, decide_eq_true_eq]
      omega
    rw [Gates]
    refine ⟨test, ht, ih ⟨fun x => a x - if test x then 2^k else 0, fun x => ?_,
      fun x y hxy => ?_⟩⟩
    · have := ha x
      rw [pow_succ] at this
      simp only [test, decide_eq_true_eq]
      split <;> omega
    · obtain ⟨le, eq⟩ := (refine_iff ht x y).mp hxy
      obtain ⟨inc, out⟩ := mono le
      dsimp only
      rw [← eq]
      refine ⟨Nat.sub_le_sub_right inc _, fun same => out ?_⟩
      simp only [test, decide_eq_true_eq] at same
      split at same <;> omega

theorem gates_iff : Gates k R q ↔ Phases R q (2^k) := ⟨Gates.phases, Phases.gates⟩

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
