import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceMatching

/-!
# Nonuniform circuit lower bounds constrain even local Boolean representatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

def Correct (P : MvPolynomial (V × V) R) :=
  ∀ s : Finset (V × V), s.card ≤ Fintype.card V → eval (point R s) P = test R s

theorem to_permanent (h : Correct P) (hc : Cost P n) (ha : Lower A)
    (ht : Covers A (Fintype.card V) P) :
    Cost (permanent V R) (price A (Fintype.card V) n) := by
  rw [← slice_permanent]
  apply transfer hc ha ht h
  intro s hs
  exact ite_eq_right (fun he => not_le_of_gt hs (hits_size he))

theorem forces (h : Correct P) (hc : Cost P n) (ha : Lower A)
    (hl : ¬ Cost (permanent V R) (price A (Fintype.card V) n)) :
    ∃ d ∈ P.support, d.support.card ≤ Fintype.card V ∧ ¬ A (repeats d) := by
  by_contra! hn
  exact hl (to_permanent h hc ha hn)

def footprint (k : ℕ) (f : MvPolynomial V R) : Visible V :=
  fun t => ∃ d ∈ f.support, d.support.card ≤ k ∧ t ⊆ repeats d

omit [Fintype V] [DecidableEq V] in
theorem footprint_lower (k : ℕ) (f : MvPolynomial V R) : Lower (footprint k f) := by
  rintro s t hs ⟨d,hd,hk,ht⟩
  exact ⟨d,hd,hk,hs.trans ht⟩

omit [Fintype V] [DecidableEq V] in
theorem footprint_le (ha : Lower F) : footprint k f ≤ F ↔ Covers F k f := by
  constructor
  · intro h d hd hk
    exact h _ ⟨d,hd,hk,Subset.rfl⟩
  rintro h s ⟨d,hd,hk,ht⟩
  exact ha ht (h d hd hk)

theorem footprint_cost (h : Correct P) (hc : Cost P n) :
    Cost (permanent V R)
      (price (footprint (Fintype.card V) P) (Fintype.card V) n) :=
  to_permanent h hc (footprint_lower _ _) ((footprint_le (footprint_lower _ _)).mp le_rfl)

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
