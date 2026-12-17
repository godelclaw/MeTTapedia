import FiveMinimum

/-!
# Reduction of the six-site floor to five-site data

One inactive column names the site removed by contraction. The five-site
premise allows repeated projected words with arbitrary rational weights.
Minimality excludes such repetitions at equality.
-/

namespace SignedFaces.Six

open Finset Incidence

abbrev I := Fin 6
abbrev Z := Words 6
abbrev Row := Finset Z
abbrev support (z : Z) := univ.filter fun i => z i ≠ 1
abbrev off (i : I) (z : Z) := (support z).erase i
abbrev Wide (i : I) (z : Z) := ∀ j, j ≠ i → z j ≠ 1
abbrev Full (z : Z) := ∀ j, z j ≠ 1
def top (T : Row) (i : I) := T.filter (Wide i)
def cube (T : Row) := T.filter Full
def layer (T : Row) (d : ℕ) := T.filter fun z => wt z = d
def level (T : Row) (i : I) (d : ℕ) := T.filter fun z => (off i z).card = d

def expansion (S : Row) (a : Z → ℚ) (c : ℚ) :=
  ∀ X : I → ℚ, (∑ z ∈ S, a z * face z X) = (∏ j, X j) + c

def reduced (T : Row) (i : I) (b : Z → ℚ) (c : ℚ) :=
  ∀ X : I → ℚ, (∑ z ∈ T, b z * ∏ j ∈ univ.erase i, (1 + slope (z j) * X j)) =
    (∏ j ∈ univ.erase i, X j) + c

def coeff (a : Z → ℚ) (i : I) (u : Letter) (z : Z) :=
  a z * (slope (z i) - slope u)

theorem contract {S : Row} {c : ℚ} {a : Z → ℚ} (h : expansion S a c)
    (i : I) (u : Letter) : reduced (keep S i u) i (coeff a i u) (-slope u * c) := by
  intro X
  let f (z : Z) := ∏ j ∈ univ.erase i, (1 + slope (z j) * X j)
  have eval (t : ℚ) :
      ∑ z ∈ S, a z * (f z * (1 + slope (z i) * t)) =
        (∏ j ∈ univ.erase i, X j) * t + c := by
    let Y := Function.update X i t
    have e : ∏ j, Y j = (∏ j ∈ univ.erase i, X j) * t := by
      rw [← prod_erase_mul _ Y (mem_univ i), show Y i = t by simp [Y]]
      exact congrArg (· * t) (prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
    rw [← e, ← h Y]
    apply sum_congr rfl
    intro z _
    rw [face, ← prod_erase_mul _ _ (mem_univ i), show Y i = t by simp [Y]]
    have eq : f z = ∏ j ∈ univ.erase i, (1 + slope (z j) * Y j) := by
      apply prod_congr rfl
      intro j hj
      rw [show Y j = X j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
    rw [eq]
  calc
    _ = (∑ z ∈ S, a z * (f z * (1 + slope (z i) * 1))) -
        (1 + slope u) * (∑ z ∈ S, a z * (f z * (1 + slope (z i) * 0))) := by
      rw [keep, sum_filter, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      by_cases e : z i = u <;> simp [e, coeff, f] <;> ring
    _ = _ := by rw [eval 1, eval 0]; ring

/-- Two low words with identical projected support at a minimum without
a constant. Slopes are opposite everywhere on that support. -/
structure Mates (T : Row) (i : I) (b : Z → ℚ) : Prop where
  mate : ∀ z ∈ T, (off i z).card = 1 ∨ (off i z).card = 2 →
    ∃ y ∈ T, y ≠ z ∧ off i y = off i z ∧ (∀ x ∈ T, off i x = off i z → x = y ∨ x = z) ∧
      (∀ j ∈ off i z, slope (y j) = -slope (z j)) ∧
      ((off i z).card = 1 → b z - b y = 1 ∨ b z - b y = -1) ∧
      ((off i z).card = 2 → b z = b y)
  factor : ∃ j, j ≠ i ∧ ∃ q : ℚ, ∀ z ∈ top T i, b z = q * slope (z j)

structure Pattern (T : Row) (i : I) (b : Z → ℚ) (c : ℚ) : Prop where
  eight : (top T i).card = 8
  gap : ∀ z ∈ T, ∀ j, i ≠ j → Wide j z → z j ≠ 1
  clash : ∃ j, j ≠ i ∧ ∀ u : Letter, u ≠ 1 →
    ∃ z ∈ T, ¬Wide i z ∧ z j = u
  half : ∀ j, j ≠ i → ∀ u : Letter, u ≠ 1 → ((top T i).filter fun z => z j = u).card = 4
  ortho : c = 0 → ∀ j k, j ≠ i → k ≠ i → j ≠ k →
    ∑ z ∈ top T i, slope (z j) * slope (z k) = 0
  shape : c = 0 → ∀ z ∈ T, Wide i z ∨ (off i z).card ≤ 2
  four : c = 0 → (level T i 2).card = 4
  pairs : c = 0 → (∀ z ∈ T, 0 < (off i z).card) → Mates T i b

/-- A statement in five variables. Column i occurs in neither polynomial. -/
def Five : Prop := ∀ (T : Row) (i : I) (b : Z → ℚ) (c : ℚ), allowed c →
  reduced T i b c → 14 ≤ T.card ∧ (T.card = 14 → Pattern T i b c)

end SignedFaces.Six
