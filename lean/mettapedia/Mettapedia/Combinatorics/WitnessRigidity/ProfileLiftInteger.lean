import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftSupply

/-!
# Exact integer checks with independently chosen rational bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

variable {A R : Type} {n m : ℕ}

namespace Base

variable [DecidableEq A] {S : Base A} {p q : A → Colour → ℕ}
variable {c d s t b k : ℕ}

abbrev Test (S : Base A) (p q : A → Colour → ℕ) (c d s t b k : ℕ) (x : A) :=
  S.bill p x (S.ports x)*d ≤ c*b ∧
  ∀ i ∈ S.ports x, 1 ≤ p x i ∧ S.due p x i*d ≤ c*p x i ∧
    1 ≤ q x i ∧ q x i ≤ k ∧
    (S.due q x i*t ≤ s*q x i ∨ ∃ j, (S.ports x).erase i = {j} ∧
      S.due q (S.step x j) j*t ≤ 3*(s*q x i))

def real (w : A → Colour → ℕ) (x : A) (i : Colour) : ℝ := w x i

omit [DecidableEq A] in
theorem cast_bill (w : A → Colour → ℕ) (x : A) (z : Finset Colour) :
    S.bill (real w) x z = ((S.bill w x z : ℕ) : ℝ) := by
  simp [bill,real]

theorem cast_due (w : A → Colour → ℕ) (x : A) (i : Colour) :
    S.due (real w) x i = ((S.due w x i : ℕ) : ℝ) := cast_bill _ _ _

theorem rational {l r : ℕ} (pos : 0 < d) (h : l*d ≤ c*r) :
    (l : ℝ) ≤ c/(d:ℝ)*r := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem of_test (hd : 0 < d) (ht : 0 < t) (hb : 1 ≤ b)
    (test : ∀ x, S.Test p q c d s t b k x) :
    S.Local (real p) (real q) (c/d) b (s/t) k where
  pos := by positivity
  base := by exact_mod_cast hb
  decay := by positivity
  small x i hi := by
    unfold real
    exact_mod_cast ((test x).2 i hi).1
  start x := by
    rw [cast_bill]
    exact rational hd (test x).1
  grow x i hi := by
    rw [cast_due]
    exact rational hd ((test x).2 i hi).2.1
  large x i hi := by
    obtain ⟨_,_,a,b,_⟩ := (test x).2 i hi
    unfold real
    exact_mod_cast And.intro a b
  pay x i hi := by
    rcases ((test x).2 i hi).2.2.2.2 with ok | ⟨j,single,ok⟩
    · left
      rw [cast_due]
      exact rational ht ok
    right
    refine ⟨j,single,?_⟩
    rw [cast_due,real,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast ok

end Base

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
