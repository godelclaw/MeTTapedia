import Mettapedia.Combinatorics.WitnessRigidity.CutGapExact

/-!
# Squarefree words in any order

The indeterminates are indexed by position labels and symbols. For
each word, evaluation on its graph picks out that word alone. The
index type is fixed as the input length varies.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable {E : Type*} {n h : ℕ}

noncomputable section

abbrev Symbols (K E : Type*) [Field K] := MvPolynomial (ℕ × E) K

def tag (K : Type*) [Field K] (pos : Fin n ↪ ℕ) (i : Fin n) (a : E) :
    Symbols K E := MvPolynomial.X (pos i,a)

def read (K : Type*) [Field K] (pos : Fin n ↪ ℕ) (x : Word E n) :
    Symbols K E →ₐ[K] K :=
  MvPolynomial.aeval fun p => if p ∈ Set.range (fun i => (pos i,x i)) then 1 else 0

theorem read_tag (pos : Fin n ↪ ℕ) (x : Word E n) (i : Fin n) (a : E) :
    read K pos x (tag K pos i a) = if x i = a then 1 else 0 := by
  have e : (pos i,a) ∈ Set.range (fun j => (pos j,x j)) ↔ x i = a := by
    constructor
    · rintro ⟨j,hj⟩
      obtain rfl := pos.injective (congrArg Prod.fst hj : pos j = pos i)
      exact congrArg Prod.snd hj
    · exact fun h => ⟨i,Prod.ext rfl h⟩
  simp only [read,tag,MvPolynomial.aeval_X,e]

theorem read_word (pos : Fin n ↪ ℕ) (x y : Word E n) :
    read K pos x (letters (tag K pos) y) = if x = y then 1 else 0 := by
  simp [letters,map_prod,read_tag,prod_ite_zero,← funext_iff]

variable [Fintype E]

theorem independent (pos : Fin n ↪ ℕ) :
    LinearIndependent K (letters (tag K pos (E := E))) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha x
  have e := congrArg (read K pos x) ha
  simpa [map_sum,map_smul,read_word,mul_ite] using e

def exampleTable (K E : Type*) [Field K] (pos : Fin n ↪ ℕ) :
    Word E n → base K (Symbols K E) := output K ∘ letters (tag K pos)

theorem extremal [Nonempty E] (pos : Fin n ↪ ℕ) (hh : 0 < h) (len : 4*h = n) :
    (∀ s, BezoutWidth.Through (Matrix.of fun x y => exampleTable K E pos (mix s x y)) 1) ∧
    Exact (exampleTable K E pos) (Fintype.card E ^ h) :=
  ⟨all_cuts _,optimal (independent pos) hh len⟩

theorem binary (pos : Fin n ↪ ℕ) (hh : 0 < h) (len : 4*h = n) :
    BezoutWidth.Tests (exampleTable K Bool pos) 1 ∧
    Exact (exampleTable K Bool pos) (2 ^ h) := by
  refine ⟨tests _,?_⟩
  simpa using (extremal (K := K) (E := Bool) pos hh len).2

end

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
