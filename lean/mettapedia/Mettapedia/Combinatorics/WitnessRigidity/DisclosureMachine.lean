import Mettapedia.Combinatorics.WitnessRigidity.DisclosureCore
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Set.Finite.List

/-!
# A clocked instance of the search core theorem

A finite instruction table inspects two stack tops. A transition pops
either stack or pushes a bit on either stack, then jumps. An absent
instruction or a stop returns the right stack. Fuel exhaustion returns
no answer. A constructor is a fixed finite list of attempts. The same
verifier checks each candidate. The charge counts machine steps and
literal output, with one unit per list entry. It does not measure Lean
evaluation time. No simulation theorem for an external model is used.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure.Machine

abbrev Word := List Bool
abbrev Table := List (Option Bool → Option Bool → Option (Fin 6 × ℕ))
abbrev Clock := Table × ℕ
abbrev Attempt := Word ⊕ Clock
abbrev Method := List Attempt
abbrev Result := ℕ × Option Word

def execute (t : Table) : ℕ → ℕ → Word → Word → Result
  | 0, _, _, _ => (0,none)
  | fuel+1, pc, l, r =>
    match t[pc]?.bind (fun row => row l.head? r.head?) with
    | none => (1,some r)
    | some (op,j) =>
      let (a,b) := match op with
        | 0 => (l.tail,r)
        | 1 => (l,r.tail)
        | 2 => (false :: l,r)
        | 3 => (true :: l,r)
        | 4 => (l,false :: r)
        | 5 => (l,true :: r)
      let u := execute t fuel j a b
      (u.1+1,u.2)

theorem steps_le (t : Table) (fuel pc : ℕ) (l r : Word) :
    (execute t fuel pc l r).1 ≤ fuel := by
  induction fuel generalizing pc l r with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [execute]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _ _ _)

def run (p : Clock) (x w : Word) := execute p.1 ((x.length+2)^p.2) 0 x w

/-- A one-step budget expires just before the halt. -/
theorem clock_matters :
    let t : Table := [fun _ _ => some (5,1)]
    (run (t,0) [] []).2 = none ∧ (run (t,1) [] []).2 = some [true] := by
  decide

def propose (x : Word) : Attempt → Result
  | .inl w => (w.length, some w)
  | .inr p => run p x []

def accepted (v : Clock) (x w : Word) := (run v x w).2 = some [true]

/-- Each transition removes at most one right-stack bit, and halting
itself consumes one tick. Acceptance thus enforces polynomial balance. -/
theorem right_length (t : Table) (fuel pc : ℕ) (l r : Word)
    (h : (execute t fuel pc l r).2 = some [true]) : r.length ≤ fuel := by
  induction fuel generalizing pc l r with
  | zero => simp [execute] at h
  | succ fuel ih =>
    rw [execute] at h
    split at h
    · have e : r = [true] := Option.some.inj h
      simp [e]
    · rename_i op j _
      have ops : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
      rcases ops with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at h
      all_goals
        have b := ih _ _ _ h
        try simp only [List.length_tail, List.length_cons] at b
        omega

theorem balanced (v : Clock) (x w : Word) (h : accepted v x w) :
    w.length ≤ (x.length+2)^v.2 := right_length _ _ _ _ _ h

def check (v : Clock) (x : Word) (a : Attempt) : Result :=
  let u := propose x a
  match u.2 with
  | none => (u.1+1,none)
  | some w =>
    let z := run v x w
    (u.1+1+z.1,if z.2 = some [true] then some w else none)

def select (v : Clock) (x : Word) : Method → Result
  | [] => (0,none)
  | a :: ps =>
    let u := check v x a
    let z := select v x ps
    (u.1+z.1,u.2.or z.2)

def success (v : Clock) (x : Word) (ps : Method) := (select v x ps).2 ≠ none

theorem checked (v : Clock) (x w : Word) (ps : Method)
    (h : (select v x ps).2 = some w) : accepted v x w := by
  induction ps with
  | nil => simp [select] at h
  | cons a ps ih =>
    simp only [select,check] at h
    cases e : (propose x a).2 with
    | none => exact ih (by simpa [e] using h)
    | some y =>
      by_cases good : (run v x y).2 = some [true]
      · have : y = w := by simpa [e,good] using h
        exact this ▸ good
      · exact ih (by simpa [e,good] using h)

theorem append (v : Clock) (x : Word) (p q : Method) :
    select v x (p ++ q) =
      ((select v x p).1 + (select v x q).1,(select v x p).2.or (select v x q).2) := by
  induction p with
  | nil => simp [select]
  | cons a p ih => cases e : (check v x a).2 <;> simp [select,ih,e,Nat.add_assoc]

theorem union (v : Clock) (p q : Method) :
    {x | success v x (p ++ q)} = {x | success v x p} ∪ {x | success v x q} := by
  ext x
  cases e : (select v x p).2 <;> simp [success,append,e]

def Poly (f : Word → ℕ) := ∃ a b : ℕ, ∀ x, f x ≤ a * (x.length+2)^b

theorem Poly.add {f g : Word → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,max b d,fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((k x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem Poly.const (k : ℕ) : Poly (fun _ => k) := ⟨k,0,by simp⟩

theorem cost (v : Clock) (p : Method) : Poly (fun x => (select v x p).1) := by
  induction p with
  | nil => exact Poly.const 0
  | cons a p ih =>
    have hp : Poly (fun x => (propose x a).1) := by
      cases a with
      | inl w => exact Poly.const w.length
      | inr c =>
        refine ⟨1,c.2,fun x => ?_⟩
        rw [one_mul]
        exact steps_le _ _ _ _ _
    have hv : Poly (fun x => (x.length+2)^v.2) := ⟨1,v.2,by simp⟩
    have hc : Poly (fun x => (check v x a).1) := by
      obtain ⟨b,d,h⟩ := (hp.add (Poly.const 1)).add hv
      refine ⟨b,d,fun x => le_trans ?_ (h x)⟩
      simp only [check]
      split
      · exact Nat.le_add_right _ _
      · exact Nat.add_le_add_left (steps_le _ _ _ _ _) _
    exact hc.add ih

/-- A fixed verifier determines its solvable domain. -/
def domain (v : Clock) : Set Word := {x | ∃ w, accepted v x w}

theorem search_core (v : Clock) :
    shared (success v) (domain v) = ∅ ↔
      ∃ s, Core List.length (domain v) (success v) s := by
  apply core_iff _ (List.finite_length_le Bool)
  · rintro x ⟨w,ok⟩
    exact ⟨[.inl w],by simp [success,select,check,propose,show (run v x w).2 = _ from ok]⟩
  · intro p q
    refine ⟨p ++ q,fun x hx => ?_⟩
    exact (Set.ext_iff.mp (union v p q) x).mpr hx

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure.Machine
