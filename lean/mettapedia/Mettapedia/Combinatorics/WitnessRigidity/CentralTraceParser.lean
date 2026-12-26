import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceHankel

/-!
# The lift with the central letter last

A word has a valid reading when all its ordinary letters precede
all its central letters. The parser distinguishes a rejected word
from the valid empty list.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def blank (v : List (Option E)) := ∀ a ∈ v, a = none

theorem blank_append (u v : List (Option E)) :
    blank (u ++ v) ↔ blank u ∧ blank v := by simp [blank,or_imp,forall_and]

noncomputable def parse : List (Option E) → Option (List E)
  | [] => some []
  | none :: v => if blank v then some [] else none
  | some a :: v => (parse v).map (List.cons a)

theorem parse_length {u : List (Option E)} {v : List E} (e : parse u = some v) :
    v.length ≤ u.length := by
  induction u generalizing v with
  | nil => simp [parse] at e; simp [← e]
  | cons a u ih =>
    cases a with
    | none =>
      rw [parse] at e
      split at e <;> simp_all
    | some a =>
      cases h : parse u with
      | none => simp [parse,h] at e
      | some b =>
        have le := ih h
        simp [parse,h] at e
        simpa [← e] using le

theorem parse_blank {u : List (Option E)} (h : blank u) : parse u = some [] := by
  cases u with
  | nil => rfl
  | cons a u =>
    obtain ⟨rfl,e⟩ : a = none ∧ blank u := by simpa [blank] using h
    simp [parse,e]

def strip (u : List (Option E)) := u.filterMap id

theorem parse_before (u v : List (Option E)) (h : none ∉ u) :
    parse (u ++ v) = (parse v).map (fun r => strip u ++ r) := by
  induction u with
  | nil => simp [strip]
  | cons a u ih =>
    cases a with
    | none => simp at h
    | some a =>
      have t : none ∉ u := by simpa using h
      rw [List.cons_append,parse,ih t]
      cases parse v <;> simp [strip]

theorem parse_after (u v : List (Option E)) (h : none ∈ u) :
    parse (u ++ v) = if blank v then parse u else none := by
  induction u with
  | nil => simp at h
  | cons a u ih =>
    cases a with
    | none =>
      rw [List.cons_append,parse,parse,blank_append]
      by_cases e : blank v <;> simp [e]
    | some a =>
      have t : none ∈ u := by simpa using h
      rw [List.cons_append,parse,ih t]
      by_cases e : blank v <;> simp [e,parse]

noncomputable def lift (f : List E → R) (x : Word (Option E) n) :=
  (parse (List.ofFn x)).elim 0 f

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
