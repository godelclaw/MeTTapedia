module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# How many bits does a handoff need?

A worker should stop if any active flag is a blocker. It knows this
rule family and learns the unknown set of blockers. For each tested
flag it observes one bit saying whether its answer was right.

A recipient gets the recorded data and then an arbitrary list of
flags. We count distinguishable messages, assuming a fixed decoder
and no other access to the teacher. The result is a worst-case bound
on information, independent of how any particular list is serialized.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.AdaptiveHandoff

abbrev Policy (n : ℕ) := Fin n → Bool

def act {n : ℕ} (p : Policy n) (flags : List (Fin n)) : Bool :=
  flags.any p

-- One sequential test per individual flag. The learner sees the
-- context, its own action, and a single pass or fail from the teacher.
def feedback {n : ℕ} (world : Policy n) (i : Fin n) (answer : Bool) : Bool :=
  answer == act world [i]

def learn {n : ℕ} (trial : Fin n → Bool → Bool) (start : Policy n) :
    List (Fin n) → Policy n
  | [] => start
  | i :: rest =>
    let guess := act start [i]
    let fix := if trial i guess then guess else !guess
    let updated := fun j => if j = i then fix else start j
    learn trial updated rest

theorem correct_one {n : ℕ} (w p : Policy n) (i : Fin n) :
    (if feedback w i (act p [i]) then act p [i] else !(act p [i])) = w i := by
  simp [feedback, act]
  cases p i <;> cases w i <;> rfl

theorem learned_bit {n : ℕ} (w p : Policy n) (training : List (Fin n)) (j : Fin n) :
    learn (feedback w) p training j = if j ∈ training then w j else p j := by
  induction training generalizing p with
  | nil => simp [learn]
  | cons i rest ih =>
    simp only [learn, correct_one, ih, List.mem_cons]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

theorem generalizes {n : ℕ} (w p : Policy n) (future : List (Fin n)) :
    act (learn (feedback w) p (List.finRange n)) future = act w future := by
  have eq : learn (feedback w) p (List.finRange n) = w := by
    funext j
    simp [learned_bit]
  rw [eq]

-- The policy can gain observable alternatives from a constant initial answer.
theorem splits {n : ℕ} (w : Policy n) (i : Fin n) (active : w i = true) :
    let p : Policy n := fun _ => false
    let q := learn (feedback w) p (List.finRange n)
    act p [] = act p [i] ∧ act q [] = false ∧ act q [i] = true := by
  dsimp only
  rw [generalizes, generalizes]
  simp [act, active]

def freeze {n : ℕ} (p : Policy n) : List (Fin n) :=
  (List.finRange n).filter p

def load {n : ℕ} (rows : List (Fin n)) : Policy n :=
  fun i => decide (i ∈ rows)

theorem restore {n : ℕ} (p : Policy n) : load (freeze p) = p := by
  funext i
  simp [load, freeze]

theorem handoff {n : ℕ} (w p : Policy n) (future : List (Fin n)) :
    let data := freeze (learn (feedback w) p (List.finRange n))
    act (load data) future = act w future := by
  dsimp only
  rw [restore, generalizes]

-- Two teachers agree on all training signals and differ on an unseen flag.
theorem omitted {n : ℕ} (training : List (Fin n)) (i : Fin n) (missing : i ∉ training) :
    ∃ a b : Policy n,
      (∀ j ∈ training, ∀ guess, feedback a j guess = feedback b j guess) ∧
      act a [i] ≠ act b [i] := by
  refine ⟨fun _ => false, fun j => decide (j = i), ?_, ?_⟩
  · intro j hj guess
    have ne : j ≠ i := by
      rintro rfl
      exact missing hj
    simp [feedback, act, ne]
  · simp [act]

/-- Correct answers to singleton queries already distinguish every
pair of different teachers. -/
theorem distinguishable {n : ℕ} {Code : Type*} (write : Policy n → Code)
    (read : Code → List (Fin n) → Bool)
    (ok : ∀ w flags, read (write w) flags = act w flags) :
    Function.Injective write := by
  intro a b eq
  funext i
  have same := congrArg (fun c => read c [i]) eq
  simpa only [ok, act, List.any_cons, List.any_nil, Bool.or_false] using same

/-- An exact handoff supports at least two to the n distinct messages. -/
theorem enough_messages {n : ℕ} {Code : Type*} [Fintype Code] (write : Policy n → Code)
    (read : Code → List (Fin n) → Bool)
    (ok : ∀ w flags, read (write w) flags = act w flags) :
    2^n ≤ Fintype.card Code := by
  have count := Fintype.card_le_of_injective write (distinguishable write read ok)
  simpa [Policy, Fintype.card_fun] using count

/-- The transmitter can be an adaptive sequence of tests. If the
learner has only k reply bits, an exact solution requires k ≥ n. -/
theorem necessary_bits {n k : ℕ} (transcript : Policy n → (Fin k → Bool))
    (answer : (Fin k → Bool) → List (Fin n) → Bool)
    (ok : ∀ w flags, answer (transcript w) flags = act w flags) :
    n ≤ k := by
  have cap := enough_messages transcript answer ok
  have le : 2^n ≤ (2:ℕ)^k := by simpa [Fintype.card_fun] using cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

/-- One negative guess per flag suffices. The resulting bit vector
can answer all subsets without retaining search histories. -/
theorem sufficient_bits {n : ℕ} :
    ∃ (transcript : Policy n → (Fin n → Bool))
      (answer : (Fin n → Bool) → List (Fin n) → Bool),
      (∀ w i, transcript w i = feedback w i false) ∧
      ∀ w flags, answer (transcript w) flags = act w flags := by
  refine ⟨fun w i => feedback w i false, fun bits => act fun i => !(bits i),
           fun _ _ => rfl, ?_⟩
  intro w flags
  have correct : (fun i => !(feedback w i false)) = w := by
    funext i
    simp [feedback, act]
  exact congrArg (fun p => act p flags) correct

end Mettapedia.CognitiveArchitecture.AdaptiveHandoff
