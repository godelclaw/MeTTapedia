import MettapediaFourColor.MicroComposition

/-!
# A consumer restricted to its declared inputs

A suffix is checked with a partial table. Undefined entries
include the copy equations, the blank slot and all the scratch
cells used by the producers. Only the original snapshot, published
conclusions and the consumer's own earlier writes can be read.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

abbrev Table := Nat → Option Claim

def agrees (t : State) (r : Table) :=
  ∀ i c, r i = some c → t.slot i = c

def ports (L : Layout) (s : State) (ps : List (Producer s)) (i : Nat) : Option Claim :=
  if i < L.count then some (s.slot i)
  else if L.count + 3 ≤ i then
    (ps[i - (L.count + 3)]?).map fun p => conclusion p.goal
  else none

def evaluate (r : Table) : Inference → Option Claim
  | .proj1 x y => some (projectionFirst x y)
  | .proj2 x y => some (projectionSecond x y)
  | .refl x => some (reflexivity x)
  | .subst1 i j k l => do substitute1? (← r i) (← r j) (← r k) (← r l)
  | .subst2 i j k l => do substitute2? (← r i) (← r j) (← r k) (← r l)

def suffix (r : Table) : List Instruction → Option Table
  | [] => some r
  | .infer a d :: es => do
    let c ← evaluate r a
    suffix (Function.update r d (some c)) es
  | _ => none

variable {L : Layout} {s t : State} {ps : List (Producer s)} {r q : Table}
    {d : Nat} {tail : List Instruction} {c : Claim}

theorem supplied (h : Delivered t d ps) (i : Nat) {p : Producer s} (m : ps[i]? = some p) :
    t.slot (d+i) = conclusion p.goal := by
  induction ps generalizing d i with
  | nil => simp at m
  | cons a ps ih =>
    cases i with
    | zero =>
      simp at m
      subst p
      exact h.1
    | succ i =>
      rw [show d + i.succ = d+1+i by omega]
      exact ih h.2 i (by simpa using m)

theorem start_ports (orig : ∀ i, i < L.count → t.slot i = s.slot i)
    (outputs : Delivered t (L.count + 3) ps) : agrees t (ports L s ps) := by
  intro i c e
  unfold ports at e
  split at e
  · next lt => cases e; exact orig i lt
  split at e
  · next ge =>
      rcases Option.map_eq_some_iff.mp e with ⟨p,h,rfl⟩
      simpa only [Nat.add_sub_of_le ge] using supplied outputs _ h
  contradiction

theorem evaluate_ok {a : Inference} (h : agrees t r) (e : evaluate r a = some c) :
    a.result t.slot = some c := by
  cases a with
  | proj1 | proj2 | refl => exact e
  | subst1 i j k l | subst2 i j k l =>
    simp only [evaluate,bind,Option.bind_eq_some_iff] at e
    obtain ⟨x,u,y,v,z,w,a,b,ok⟩ := e
    simp only [Inference.result,h i _ u,h j _ v,h k _ w,h l _ b,ok]

theorem suffix_ok (h : agrees t r) (e : suffix r tail = some q) :
    ∃ u, tail.foldlM step t = some u ∧ agrees u q := by
  induction tail generalizing t r with
  | nil => cases e; exact ⟨_,rfl,h⟩
  | cons op es ih =>
    cases op with
    | «opaque» | define => contradiction
    | infer a d =>
      simp only [suffix,bind,Option.bind_eq_some_iff] at e
      obtain ⟨v,res,more⟩ := e
      let u := {t with slot := Function.update t.slot d v}
      have current : agrees u (Function.update r d (some v)) := by
        intro i c a
        by_cases eq : i = d
        · subst i; simp at a; simp [u,a]
        simpa [u,eq] using h i c (by simpa [eq] using a)
      obtain ⟨w,ok,out⟩ := ih current more
      have issued : step t (.infer a d) = some u := by simp [step,evaluate_ok h res,u]
      exact ⟨w,by simp [issued,ok],out⟩

theorem consumer (e : suffix (ports L s ps) tail = some q) (out : q d = some c) :
    Consumer L s ps tail d c := by
  intro t orig outputs
  obtain ⟨v,run,ok⟩ := suffix_ok (start_ports orig outputs) e
  exact ⟨v,run,ok _ _ out⟩

end FourColor.MicroLink
