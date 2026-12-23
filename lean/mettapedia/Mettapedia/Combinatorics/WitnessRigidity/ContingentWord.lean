import Mettapedia.Combinatorics.WitnessRigidity.ContingentDeterministic
import Mathlib.Data.Fintype.BigOperators

/-!
# An exact obstruction with a visible verifier

A hidden word forbids just one sequence of actions. A mismatch wins
immediately. A complete match leaves the controller stuck forever.
The report tells the remaining length, or announces success. Thus the
current verifier is visible and even the *set* of possible next reports
is visible. Which named action produces which report can be hidden.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Word
open Finset
variable {A : Type*}

abbrev State (A : Type*) := Option (List A)

def initial {n : ℕ} (x : Fin n → A) : State A := some (List.ofFn x)

def population (A : Type*) (n : ℕ) := Set.range (@initial A n)

variable [DecidableEq A]

def step : State A → A → State A
  | none, _ => none
  | some [], _ => some []
  | some (b :: l), a => if b = a then some l else none

def game (A : Type*) [DecidableEq A] : Process (State A) A (Option ℕ) Unit where
  go := step
  see s := s.map List.length
  check o _ := o = none

@[simp] theorem report {n : ℕ} (x : Fin n → A) :
    (game A).see (initial x) = some n := by simp [game,initial]

theorem common (n : ℕ) : System.uniform (game A).see (population A n) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [report,report]

theorem match_reports [Nontrivial A] : (game A).Matches := by
  intro x y e a
  change x.map List.length = y.map List.length at e
  cases x with
  | none =>
    cases y with
    | none => exact ⟨a,rfl⟩
    | some l => simp at e
  | some l =>
    cases y with
    | none => simp at e
    | some k =>
      cases l with
      | nil =>
        cases k with
        | nil => exact ⟨a,rfl⟩
        | cons => simp at e
      | cons x l =>
        cases k with
        | nil => simp at e
        | cons y k =>
          by_cases h : x = a
          · exact ⟨y,by simp [game,step,h,show l.length = k.length by simpa using e]⟩
          · obtain ⟨b,hb⟩ := exists_ne y
            exact ⟨b,by simp [game,step,h,hb.symm]⟩

theorem not_predicts [Nontrivial A] : ¬ (game A).Predicts := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne A
  intro h
  have bad := h (x := some [a]) (y := some [b]) rfl a
  simp [game,step,ne.symm] at bad

/-- Play a word without using feedback. -/
def play : (l : List A) → Plan A (Option ℕ) Unit l.length
  | [] => .finish ()
  | a :: l => .move a (fun _ => play l)

theorem play_none (l : List A) : (game A).system.safe (play l) none := by
  induction l with
  | nil => rw [play,Process.finish]; rfl
  | cons a l ih => rw [play,Process.move]; exact ih

theorem play_iff (l k : List A) (len : l.length = k.length) :
    (game A).system.safe (play l) (some k) ↔ k ≠ l := by
  induction l generalizing k with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len.symm
    rw [play,Process.finish]
    simp [game]
  | cons a l ih =>
    cases k with
    | nil => simp at len
    | cons b k =>
      rw [play,Process.move]
      change (game A).system.safe (play l) (step (some (b :: k)) a) ↔ _
      by_cases e : b = a
      · subst b
        simp only [step,↓reduceIte,ih k (by simpa using len)]
        simp
      · simp only [step,e,↓reduceIte]
        simp [play_none,e]

/-- Every strict subset can win by playing a missing word. -/
theorem wins_missing {n : ℕ} {s : Set (State A)} (sub : s ⊆ population A n)
    (x : Fin n → A) (missing : initial x ∉ s) : (game A).system.wins s n := by
  have win : (game A).system.wins s (List.ofFn x).length := by
    refine ⟨play (List.ofFn x),?_⟩
    intro z hz
    obtain ⟨y,rfl⟩ := sub hz
    apply (play_iff _ _ (by simp)).mpr
    exact fun eq => missing (by unfold initial at *; rw [← eq]; exact hz)
  simpa using win

/-- The matching branch survives every attempted move. Extra time cannot
restore a missed opportunity. -/
theorem never [Nonempty A] (n k : ℕ) : ¬ (game A).system.wins (population A n) k := by
  have no (m : ℕ) : ¬ (game A).system.wins (population A m) 0 := by
    rw [System.zero]
    rintro ⟨w,h⟩
    let x : Fin m → A := fun _ => Classical.arbitrary A
    have := h (initial x) ⟨x,rfl⟩
    change (game A).see (initial x) = none at this
    simp at this
  induction k generalizing n with
  | zero => exact no n
  | succ k ih =>
    rw [System.succ]
    rintro (win | ⟨a,_,win⟩)
    · exact no n win
    cases n with
    | zero =>
      apply ih 0
      apply (game A).system.wins_down _ (win (some 0))
      rintro _ ⟨x,rfl⟩
      exact ⟨initial x,⟨x,rfl⟩,by simp [game,Process.system,step,initial]⟩
    | succ n =>
      apply ih n
      apply (game A).system.wins_down _ (win (some n))
      rintro _ ⟨x,rfl⟩
      exact ⟨initial (Fin.cons a x),⟨_,rfl⟩,by simp [game,Process.system,step,initial]⟩

theorem iff_missing [Nonempty A] {n : ℕ} {s : Set (State A)} (sub : s ⊆ population A n) :
    (game A).system.wins s n ↔ s ≠ population A n := by
  constructor
  · rintro h rfl; exact never n n h
  · intro ne
    have : ¬ population A n ⊆ s := fun h => ne (Set.Subset.antisymm sub h)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.not_subset.mp this
    exact wins_missing sub x hx

omit [DecidableEq A] in
theorem size [Fintype A] (n : ℕ) :
    ∃ t : Finset (State A), ↑t = population A n ∧ t.card = Fintype.card A ^ n := by
  let f : (Fin n → A) ↪ State A := ⟨initial,fun _ _ h => List.ofFn_injective (Option.some.inj h)⟩
  refine ⟨univ.map f,?_,by rw [card_map,card_univ,Fintype.card_fun,Fintype.card_fin]⟩
  ext x
  simp [population,f]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Word
