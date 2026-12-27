import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackLines

/-!
# A one-comparison refutation with the original constraints as an initial segment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {m n : ℕ}

abbrev Source (X Y : Type*) (m : ℕ) := Fin m → Test X Y

structure RCC (F : Source X Y m) (n : ℕ) (D : ℕ → Test X Y) : Prop where
  positive : 0 < n
  contains : m ≤ n
  first : ∀ i : Fin m, D i = F i
  lines : ∀ i, i < n → single (D i)
  steps : ∀ i, m ≤ i → i < n →
    ∃ j k, j < i ∧ k < i ∧ ∀ x y, D j x y → D k x y → D i x y
  last : ∀ x y, ¬D (n-1) x y

theorem RCC.sound {F : Source X Y m} {D : ℕ → Test X Y} (h : RCC F n D)
    (x : X) (y : Y) : ∃ i, ¬F i x y := by
  by_contra! no
  have valid (i : ℕ) (hi : i < n) : D i x y := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases l : i < m
      · exact (h.first ⟨i,l⟩).symm ▸ no ⟨i,l⟩
      obtain ⟨j,k,s,t,e⟩ := h.steps _ (by omega) hi
      exact e _ _ (ih _ s (s.trans hi)) (ih _ t (t.trans hi))
  exact h.last x y (valid _ (Nat.sub_lt h.positive (by decide)))

def attach (F : Source X Y m) (Q : Map X Y I) (D : ℕ → Line I) (i : ℕ) : Test X Y :=
  if h : i < m then F ⟨i,h⟩ else fun x y => (D (i-m)).holds (Q x y)

variable {F : Source X Y m} {Q : Map X Y I} {D : ℕ → Line I}

theorem init (i : Fin m) : attach F Q D i = F i := by
  simp [attach,i.isLt]

theorem translated (i : ℕ) :
    attach F Q D (m+i) = fun x y => (D i).holds (Q x y) := by
  simp [attach]

def weakened (F : Source X Y m) (Q : Map X Y I) (A : Conditions I) :=
  ∀ C, A C → ∃ i, ∀ x y, F i x y → C (Q x y)

theorem parents {i j k : ℕ} (a : j < i) (b : k < i)
    (h : entails (D j) (D k) (D i)) :
    m+j < m+i ∧ m+k < m+i ∧ ∀ x y,
    attach F Q D (m+j) x y → attach F Q D (m+k) x y → attach F Q D (m+i) x y := by
  simp only [translated]
  exact ⟨by omega,by omega,fun x y => h _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
