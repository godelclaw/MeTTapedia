import Mettapedia.Combinatorics.WitnessRigidity.PatternRateProduct

/-!
# Concatenating and flattening independent repetitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

variable {W X P : Type*} {R : W → X → Prop} {r k n m : ℕ} [Fintype W]

def append (R : W → X → Prop) (n m : ℕ) :
    Product (repeatTest R n) (repeatTest R m) (repeatTest R (n+m)) where
  row := Fin.append
  col := Fin.append
  test := by
    intro a b x y
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m i),
        fun i => by simpa using h (Fin.natAdd n i)⟩
    · rintro ⟨l,r⟩ i
      cases i using Fin.addCases with
      | left i => simpa using l i
      | right i => simpa using r i

theorem free_mul (R : W → X → Prop) (n m : ℕ) :
    free R n * free R m ≤ free R (n+m) :=
  (append R n m).free_mul

theorem priced_mul (R : W → X → Prop) (n m : ℕ) :
    priced R n * priced R m ≤ priced R (n+m) :=
  (append R n m).ordered_mul

def flatten (W : Type*) (m n : ℕ) : (Fin m → Fin n → W) ≃ (Fin (m*n) → W) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

omit [Fintype W] in
theorem flatten_test {w : Fin m → Fin n → W} {x : Fin m → Fin n → X} :
    repeatTest R (m*n) (flatten W m n w) (flatten X m n x) ↔
      repeatTest (repeatTest R n) m w x := by
  constructor
  · intro h i j
    simpa [flatten] using h (finProdFinEquiv (i,j))
  · intro h a
    exact h (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

theorem flatten_free (R : W → X → Prop) (m n : ℕ) :
    free (repeatTest R n) m ≤ free R (m*n) := by
  obtain ⟨w,x,p⟩ := free_iff.mp
    (show free (repeatTest R n) m ≤ free (repeatTest R n) m from le_rfl)
  exact free_iff.mpr ⟨flatten W m n ∘ w,flatten X m n ∘ x,
    (flatten W m n).injective.comp p.1,fun _ => mem_univ _,
    fun i => flatten_test.mpr (p.2.2.1 i),
    fun i j h e => p.2.2.2 i j h (flatten_test.mp e)⟩

/-- A single certificate on n coordinates gives a lower bound for
unpriced independent copies at every multiple of n. -/
theorem amplify (b : Blocks (repeatTest R n) univ r (k+1)) (m : ℕ) :
    r^m ≤ (m*k+1) * free R (m*n) :=
  (power_free b m).trans (Nat.mul_le_mul_left _ (flatten_free R m n))

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
