import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mettapedia.Combinatorics.WitnessRigidity.ObservationBits

/-!
# Weighted polynomial observations

Observations are field-valued readings on a common domain. Costs add
under multiplication and may be zero. At level n the contribution of
a local family A is measured modulo all cheaper global observations.
This can be smaller than the corresponding local rank increment.

All ranks are independent of any ordering of the readings. To obtain
standard monomials we refine the cost order by degree lexicographic
order, also in the presence of zero-cost variables.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

variable {I X K : Type*} [Field K] [Fintype I] {v : I → X → K}
  {c : (I →₀ ℕ) →+ ℕ} {a b : I →₀ ℕ}

def word (v : I → X → K) (a : I →₀ ℕ) (x : X) := ∏ i, v i x ^ a i

theorem word_add (v : I → X → K) (a b : I →₀ ℕ) :
    word v (a+b) = word v a * word v b := by
  ext x
  simp [word,pow_add,prod_mul_distrib]

def space (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (A : Finset I) (d : ℕ) :=
  Submodule.span K (word v '' {a | a.support ⊆ A ∧ c a ≤ d})

def cheaper (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (d : ℕ) :=
  Submodule.span K (word v '' {a | c a < d})

noncomputable def gain (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (A : Finset I) (n : ℕ) :=
  finrank K ↥(space v c A n ⊔ cheaper v c n) - finrank K (cheaper v c n)

noncomputable def profile (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (A : Finset I) (d : ℕ) :=
  ∑ n ∈ range (d+1), gain v c A n

noncomputable def key (c : (I →₀ ℕ) →+ ℕ) (a : I →₀ ℕ) : ℕ ×ₗ DegLex (I →₀ ℕ) :=
  toLex (c a, toDegLex a)

omit [Fintype I] in
theorem key_inj (c : (I →₀ ℕ) →+ ℕ) : Function.Injective (key c) :=
  fun _ _ h => toDegLex.injective (Prod.mk.inj (toLex.injective h)).2

variable [LinearOrder I]

omit [Fintype I] in
theorem key_add (lt : key c a < key c b) (t : I →₀ ℕ) :
    key c (a+t) < key c (b+t) := by
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,map_add,toDegLex_add] at lt ⊢
  rcases lt with h|⟨h,g⟩
  · exact Or.inl (Nat.add_lt_add_right h _)
  exact Or.inr ⟨by rw [h],add_lt_add_left g _⟩

def prior (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (a : I →₀ ℕ) :=
  Submodule.span K (word v '' {b | key c b < key c a})

def Standard (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (a : I →₀ ℕ) :=
  word v a ∉ prior v c a

theorem prior_mul {f : X → K} (mem : f ∈ prior v c a) (t : I →₀ ℕ) :
    f * word v t ∈ prior v c (a+t) := by
  induction mem using Submodule.span_induction with
  | mem f h =>
    obtain ⟨b,hb,rfl⟩ := h
    exact Submodule.subset_span ⟨b+t,key_add hb t,word_add _ _ _⟩
  | zero => simp
  | add _ _ _ _ x y => rw [add_mul]; exact Submodule.add_mem _ x y
  | smul a _ _ x => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a x

theorem Standard.divisor (st : Standard v c a) (le : b ≤ a) : Standard v c b := by
  intro mem
  have t := prior_mul mem (a-b)
  rw [← word_add,add_tsub_cancel_of_le le] at t
  exact st t

theorem cheap_prior (a : I →₀ ℕ) : cheaper v c (c a) ≤ prior v c a := by
  apply Submodule.span_mono
  apply Set.image_mono
  exact fun b h => Prod.Lex.left _ _ h

end Mettapedia.Combinatorics.WitnessRigidity.Graded
