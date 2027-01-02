module

public import Mettapedia.CognitiveArchitecture.PriceOfRacing

/-!
# One checked answer, agreement, or a team of specialists

A worker may submit one answer to each job. A missing, late or rejected
answer earns no credit. Time includes checking and coordination under
the schedule being measured. A shared verifier may change those times.

For a fixed trace a larger required number of verified supporters
cannot increase coverage. Raw agreement can still be wrong. Combining
answers from different workers is sound when each job can be verified
separately and their conjunction suffices. The last example shows why
a joint check can be indispensable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.VerifiedTeam

open PriceOfRacing Finset

variable {Worker Job Answer : Type*}

structure Submission (Answer : Type*) where
  answer : Answer
  checkedAt : Nat
  deriving DecidableEq

def accepted (judge : Job → Answer → Bool)
    (trace : Worker → Job → Option (Submission Answer)) (deadline : Nat)
    (i : Worker) : Wins Job :=
  fun j => match trace i j with
    | none => false
    | some r => decide (r.checkedAt ≤ deadline) && judge j r.answer

variable (s : Finset Worker) (wins : Worker → Wins Job)

/-- Count each worker once. Repeating a receipt from the same worker
cannot form a majority. -/
def supporters (q : Nat) : Wins Job := fun j =>
  decide (q ≤ (s.filter fun i => wins i j).card)

theorem one_iff (j : Job) :
    supporters s wins 1 j = true ↔ ∃ i ∈ s, wins i j = true := by
  simp [supporters, Finset.one_le_card, Finset.Nonempty]

theorem one_is_coverage : supporters s wins 1 = covered wins s := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [one_iff, covered, decide_eq_true_eq]

theorem fewer_required {m n : Nat} (le : m ≤ n) {j : Job}
    (met : supporters s wins n j = true) : supporters s wins m j = true :=
  decide_eq_true (le.trans (of_decide_eq_true met))

/-- If there is a unique acceptable answer, three supporters among
five workers are precisely three votes for that answer. Without
uniqueness, valid but different answers may each lack a majority. -/
theorem unique_answer [DecidableEq Answer]
    (submit : Worker → Job → Option Answer) (right : Job → Answer)
    (exactly : ∀ i j, wins i j = true ↔ submit i j = some (right j)) (j : Job) (q : Nat) :
    supporters s wins q j = true ↔
      q ≤ (s.filter fun i => submit i j = some (right j)).card := by
  simp [supporters, exactly]

/-- On a common set of jobs the benefit of accepting one verified
answer over requiring q is the weight of the cases the latter loses.
There is no independence or identical-distribution premise. -/
theorem cost_of_agreement [Fintype Job] (weight : Job → ℚ) (q : Nat) (hq : 1 ≤ q) :
    value weight (supporters s wins 1) - value weight (supporters s wins q) =
      value weight (only (supporters s wins 1) (supporters s wins q)) := by
  rw [difference]
  have zero : value weight (only (supporters s wins q) (supporters s wins 1)) = 0 := by
    apply sum_eq_zero
    intro j _
    cases eq : supporters s wins q j with
    | false => simp [only, eq]
    | true => simp [only, eq, fewer_required s wins hq eq]
  rw [zero, sub_zero]

/-- Net benefit against a separately measured solo run. Extra cost and
job weights must be in common units. Correlated errors and interference
are represented by the actual outcomes on the same jobs. -/
theorem beats_solo_iff [Fintype Job] (weight : Job → ℚ) (solo : Wins Job) (extra : ℚ) :
    value weight solo < value weight (supporters s wins 1) - extra ↔
    extra + value weight (only solo (supporters s wins 1)) <
      value weight (only (supporters s wins 1) solo) := by
  have eq := difference weight (supporters s wins 1) solo
  constructor <;> intro _ <;> linarith

/-- Each component can be assigned a verified worker. This is a
mathematical selection after checking, with no claim that the good
workers can be identified before the results arrive. -/
theorem assign_iff :
    (∀ j, supporters s wins 1 j = true) ↔
    ∃ assign : Job → Worker, ∀ j, assign j ∈ s ∧ wins (assign j) j = true := by
  simp_rw [one_iff]
  exact Classical.skolem

/-- A sufficient contract for reassembling the job. -/
theorem assembled (submit : Worker → Job → Answer) (good : Job → Answer → Prop)
    (valid : ∀ i ∈ s, ∀ j, wins i j = true → good j (submit i j))
    (complete : ∀ j, supporters s wins 1 j = true)
    (joint : (Job → Answer) → Prop)
    (separable : ∀ a, (∀ j, good j (a j)) → joint a) :
    ∃ assign : Job → Worker, (∀ j, assign j ∈ s) ∧ joint (fun j => submit (assign j) j) := by
  obtain ⟨pick, ok⟩ := (assign_iff s wins).mp complete
  exact ⟨pick, fun j => (ok j).1, separable _ (fun j => valid _ (ok j).1 _ (ok j).2)⟩

/-! ## When is the complete set of answers ready?

Record the time of each first verified answer in one common run. For
this calculation assign a missing or invalid answer a time strictly
after the measurement window. The sentinel caps reported times but
cannot produce a success inside that window.
-/

section Timing

variable (jobs : Finset Job) (time : Worker → Job → Nat) (window : Nat)

def earliest (j : Job) : Nat :=
  (insert (window + 1) (s.image (fun i => time i j))).min' ⟨_, mem_insert_self _ _⟩

theorem earliest_iff {d : Nat} (inside : d ≤ window) (j : Job) :
    earliest s time window j ≤ d ↔ ∃ i ∈ s, time i j ≤ d := by
  constructor
  · intro met
    have mem : earliest s time window j ∈ insert (window + 1)
        (s.image (fun i => time i j)) := min'_mem _ _
    rcases mem_insert.mp mem with late | found
    · omega
    obtain ⟨i, hi, eq⟩ := mem_image.mp found
    exact ⟨i, hi, eq.le.trans met⟩
  · rintro ⟨i, hi, ok⟩
    exact le_trans (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))) ok

def assembledAt (joinCost : Nat) : Nat :=
  jobs.sup (earliest s time window) + joinCost

/-- Each job may have a different first verified worker. The final
assembly and check still have to fit in the remaining time. -/
theorem deadline_iff {deadline : Nat} (inside : deadline ≤ window) (joinCost : Nat) :
    assembledAt s jobs time window joinCost ≤ deadline ↔
      joinCost ≤ deadline ∧ ∀ j ∈ jobs, ∃ i ∈ s, time i j + joinCost ≤ deadline := by
  unfold assembledAt
  by_cases enough : joinCost ≤ deadline
  · rw [← Nat.le_sub_iff_add_le enough, Finset.sup_le_iff, and_iff_right enough]
    simp_rw [earliest_iff s time window ((Nat.sub_le deadline joinCost).trans inside),
      Nat.le_sub_iff_add_le enough]
  · constructor
    · intro h
      omega
    · exact fun h => False.elim (enough h.1)

end Timing

/-! ## When the test can be wrong

Each trace is a complete ordered slate, including the potential replies
after a test would have stopped. The score is one for a correct selection
and zero for either a wrong selection or abstention. A separate penalty
for false acceptance also needs data about jobs with no correct reply.
-/

/-- Audit an ordered list of proposals after the fact. Truth is supplied
separately. A test can accept a wrong answer or miss a right one. -/
structure Check where
  right : Bool
  passed : Bool

namespace Check

def choseRight (xs : List Check) := (xs.find? passed).any right
def firstMiss (xs : List Check) := (xs.find? right).any (fun c => !c.passed)
def beforeFirst (xs : List Check) := xs.takeWhile (fun c => !c.right)

/-- With no correct proposal the loss of coverage is zero. On a covered
job it takes either an early false pass or rejection of the first correct
answer to lose that job. Later rejections and false passes need no charge. -/
theorem loss {xs : List Check} (present : xs.any right = true)
    (lost : choseRight xs = false) :
    firstMiss xs = true ∨ (beforeFirst xs).any passed = true := by
  induction xs with
  | nil => simp at present
  | cons c xs ih =>
    obtain ⟨r, p⟩ := c
    cases r <;> cases p <;> simp [choseRight, firstMiss, beforeFirst, -List.any_eq_true] at *
    tauto

/-- Count a wrong pass only on a job with a correct proposal, and only
ahead of that proposal. Weights can include common causes of test errors. -/
def exposure (w : Job → ℚ) [Fintype Job] (trace : Job → List Check)
    (charge : Check → Bool) : ℚ :=
  ∑ j, if (trace j).any right then w j * ((beforeFirst (trace j)).countP charge : ℚ) else 0

/-- If the first valid answer is missed on at most a β fraction of the
covered mass, and at most an α fraction of the preceding wrong proposals
pass, the following coverage is guaranteed. Both rates refer to these
specific positions under the actual ranking. No independence is needed. -/
theorem coverage_floor [Fintype Job] (w : Job → ℚ) (nonneg : ∀ j, 0 ≤ w j)
    (trace : Job → List Check) (α β : ℚ)
    (bad : exposure w trace passed ≤ α * exposure w trace (fun _ => true))
    (miss : value w (firstMiss ∘ trace) ≤ β * value w (fun j => (trace j).any right)) :
    (1 - β) * value w (fun j => (trace j).any right) - α * exposure w trace (fun _ => true) ≤
      value w (choseRight ∘ trace) := by
  have bound : value w (fun j => (trace j).any right) ≤
      value w (choseRight ∘ trace) + value w (firstMiss ∘ trace) + exposure w trace passed := by
    unfold value exposure
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hw := nonneg j
    simp only [Function.comp_apply]
    have hn : 0 ≤ w j * ((beforeFirst (trace j)).countP passed : ℚ) :=
      mul_nonneg hw (by positivity)
    split_ifs <;> try linarith
    rename_i available result rejected
    have err := (loss available (Bool.eq_false_iff.mpr result)).resolve_left rejected
    have pos : 0 < (beforeFirst (trace j)).countP passed :=
      List.countP_pos_iff.mpr (List.any_eq_true.mp err)
    have one : (1 : ℚ) ≤ ((beforeFirst (trace j)).countP passed : ℚ) :=
      by exact_mod_cast show 1 ≤ (beforeFirst (trace j)).countP passed from pos
    linarith [le_mul_of_one_le_right hw one]
  linarith

end Check

namespace Controls

def specialists (i j : Fin 5) : Bool := i == j

theorem five_specialists :
    (∀ j, supporters univ specialists 1 j = true) ∧
    (∀ j, supporters univ specialists 3 j = false) ∧
    ¬ ∃ i, ∀ j, specialists i j = true := by decide

/-- Each diagonal answer is ready at tick 1. Every individual worker
must wait until tick 6 for its whole set. A join costing five ticks
consumes the entire elapsed-time advantage. -/
theorem five_timings :
    let times := fun i j : Fin 5 => if i = j then 1 else 6
    assembledAt univ univ times 6 0 = 1 ∧
    assembledAt univ univ times 6 5 = 6 ∧
    ∀ i, assembledAt {i} univ times 6 0 = 6 := by decide

/-- Even five identical votes can back a rejected answer. -/
theorem identical_mistake :
    let sent := fun (_ : Fin 5) (_ : Unit) => some (Submission.mk false 1)
    let ok := accepted (fun _ x => x) sent 1
    (∀ i, sent i () = some ⟨false, 1⟩) ∧ supporters univ ok 1 () = false := by decide

/-- Five workers report a hidden fair bit. Independently of the bit, draw
the set of correct workers with weights out of 49. A given set of positive
reports `s` has probability `(w s + w sᶜ) / 98`.

The two laws agree on every visible report pattern. Each worker is correct
with probability 4/7 and every pair is correct together with probability
16/49, so correctness is pairwise independent. A 3–2 majority is always
right under the first law and always wrong under the second. A verifier
accepting any correct report covers more cases under the second law. -/
theorem same_reports_different_coverage :
    let mass (w : Finset (Fin 5) → ℕ) (p : Finset (Fin 5) → Bool) :=
      ∑ s ∈ (univ : Finset (Fin 5)).powerset, if p s then w s else 0
    let stats (w : Finset (Fin 5) → ℕ) :=
      mass w (fun _ => true) = 49 ∧
      (∀ i, mass w (fun s => decide (i ∈ s)) = 28) ∧
      (∀ i j, i ≠ j → mass w (fun s => decide (i ∈ s ∧ j ∈ s)) = 16)
    let score w q := mass w (supporters univ (fun i s => decide (i ∈ s)) q)
    ∃ a b, stats a ∧ stats b ∧
      (∀ s, a s + a sᶜ = b s + b sᶜ) ∧
      (∀ s, s.card = 3 → a s = 3 ∧ a sᶜ = 0 ∧ b s = 0 ∧ b sᶜ = 3) ∧
      score a 1 = 46 ∧ score b 1 = 49 ∧ score a 3 = 41 ∧ score b 3 = 19 := by
  -- Each entry is the weight per subset of a given size.
  refine ⟨fun s => [3, 1, 0, 3, 2, 1].getD s.card 0,
    fun s => [0, 0, 3, 0, 3, 4].getD s.card 0, ?_⟩
  decide

/-- Two local fields accept either bit. The whole plan requires that
the two fields agree. Both workers submit consistent plans, yet a
component-wise splice fails the joint check. -/
theorem need_joint_check :
    let submit := fun (i _ : Bool) => i
    let joint := fun x : Bool → Bool => x false = x true
    (∀ i, joint (submit i)) ∧ ¬ joint (fun j => submit j j) := by decide

end Controls
end Mettapedia.CognitiveArchitecture.VerifiedTeam
