import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceProfile

/-!
# The normal form for a central letter

In degree n a trace is determined by the list of ordinary letters
in order. All remaining positions carry the central letter, encoded
by none. The recursion sums the coefficients of all representatives
by the first position of the original word.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def collect : {n : ℕ} → (Word (Option E) n → R) → List E → R
  | 0, f, u => if u = [] then f Fin.elim0 else 0
  | n+1, f, u =>
      collect (n := n) (f ∘ PrefixRank.cons none) u +
        match u with
        | [] => 0
        | x :: v => collect (n := n) (f ∘ PrefixRank.cons (some x)) v

theorem collect_empty (f : Word (Option E) n → R) :
    collect f [] = f (fun _ => none) := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Word (Option E) 0) = fun _ => none := Subsingleton.elim _ _
    simp [collect,e]
  | succ n ih =>
    have e : PrefixRank.cons none (fun _ : Fin n => (none : Option E)) =
        fun _ => none := by
      funext i
      cases i using Fin.cases <;> simp [PrefixRank.cons]
    simp [collect,ih,e]

theorem collect_long (f : Word (Option E) n → R) (u : List E) (h : n < u.length) :
    collect f u = 0 := by
  induction n generalizing u with
  | zero => simp [collect,show u ≠ [] by rintro rfl; simp at h]
  | succ n ih =>
    cases u with
    | nil => simp at h
    | cons x v =>
      rw [collect,ih _ _ (by omega)]
      simp only [zero_add]
      exact ih _ _ (by simpa using h)

theorem collect_linear (c : Fin a → R) (f : Fin a → Word (Option E) n → R) (u : List E) :
    collect (fun y => ∑ i, c i * f i y) u = ∑ i, c i * collect (f i) u := by
  induction n generalizing u with
  | zero => by_cases e : u = [] <;> simp [collect,e]
  | succ n ih =>
    cases u with
    | nil => simp only [collect_empty]
    | cons x v =>
      simp only [collect,Function.comp_def,mul_add,sum_add_distrib]
      rw [ih (fun i y => f i (PrefixRank.cons none y)),
        ih (fun i y => f i (PrefixRank.cons (some x) y))]

def Traces (n : ℕ) (f : List E → R) (s : ℕ) :=
  ∃ g : Word (Option E) n → R, Produces g s ∧ collect g = f

def Short (n : ℕ) (f : List E → R) := ∀ u, n < u.length → f u = 0

theorem short_of_program {f : List E → R} (p : Traces n f s) : Short n f := by
  obtain ⟨g,_,rfl⟩ := p
  exact collect_long g

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
