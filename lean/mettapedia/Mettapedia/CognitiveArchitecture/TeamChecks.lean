module

public import Mettapedia.CognitiveArchitecture.VerifiedTeam
public import Mathlib.Order.Interval.Finset.Nat

/-!
# How many distinct proposals need checking?

For one job there is one correct answer. Each responding worker supplies
one candidate. The identities of the workers who made a mistake are
unknown. If at least `q > 0` workers are correct, exactly the candidates
with at least `q` supporters can be correct given the replies alone.

We count distinct candidates to submit to an external checker. Acceptance
requires a successful check, even for the last remaining possibility.
Nothing here awards trust to a vote, supplies an error bound for a model,
or assumes independent errors. The worker set can be the replies available
at a deadline, provided the premise holds for that set.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.VerifiedTeam

open Finset

variable {Worker Answer : Type*} [DecidableEq Answer]
  (s : Finset Worker) (report : Worker → Answer)

def votes (a : Answer) := (s.filter fun i => report i = a).card

def shortlist (q : ℕ) :=
  (s.image report).filter fun a => q ≤ votes s report a

theorem mem_shortlist {q : ℕ} (pos : 0 < q) (a : Answer) :
    a ∈ shortlist s report q ↔ q ≤ votes s report a := by
  refine ⟨fun h => (mem_filter.mp h).2, fun enough => mem_filter.mpr ⟨?_, enough⟩⟩
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le pos enough)
  obtain ⟨inside, hit⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨i, inside, hit⟩

theorem mem_shortlist_iff_supporters {q : ℕ} (pos : 0 < q) (a : Answer) :
    a ∈ shortlist s report q ↔ supporters s (fun i _ => report i == a) q () = true := by
  simp [mem_shortlist s report pos, supporters, votes]

/-- With no bound excluding an entirely wrong team, even an answer
absent from all the replies is compatible. -/
theorem compatible (f : ℕ) (a : Answer) :
    (s.filter fun i => report i ≠ a).card ≤ f ↔ s.card - f ≤ votes s report a := by
  have count := card_filter_add_card_filter_not (s := s) (fun i => report i = a)
  unfold votes
  change (s.filter fun i => ¬ report i = a).card ≤ f ↔ _
  omega

/-- An independent verifier can check one representative per answer.
Any shorter list leaves out a possible truth. -/
theorem covers_iff {q : ℕ} (pos : 0 < q) (checks : Finset Answer) :
    (∀ a, q ≤ votes s report a → a ∈ checks) ↔ shortlist s report q ⊆ checks := by
  constructor
  · intro h a ha
    exact h a ((mem_shortlist s report pos a).mp ha)
  · intro h a ha
    exact h ((mem_shortlist s report pos a).mpr ha)

theorem capacity (q : ℕ) :
    (shortlist s report q).card * q ≤ s.card := by
  calc
    _ = ∑ _a ∈ shortlist s report q, q := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ a ∈ shortlist s report q, votes s report a :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ a ∈ s.image report, votes s report a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := (card_eq_sum_card_image report s).symm

/-- Rank the distinct replies, breaking ties in any way. The selection
can omit an answer only if it has filled its budget with answers that
received at least as many votes. -/
def Top (k : ℕ) (checks : Finset Answer) : Prop :=
  checks ⊆ s.image report ∧ checks.card ≤ k ∧
  ∀ a ∈ s.image report, a ∉ checks →
    checks.card = k ∧ ∀ b ∈ checks, votes s report a ≤ votes s report b

/-- The order itself requires no accuracy estimate. A bound on the number
of correct replies tells us how far down the ranking to check. -/
theorem top_covers {q k : ℕ} {checks : Finset Answer} (pos : 0 < q)
    (ranked : Top s report k checks) (fits : s.card / q ≤ k) :
    ∀ a, q ≤ votes s report a → a ∈ checks := by
  intro a enough
  by_contra omitted
  have here := (mem_shortlist s report pos a).mpr enough
  obtain ⟨full, before⟩ := ranked.2.2 a (mem_filter.mp here).1 omitted
  have sub : insert a checks ⊆ shortlist s report q := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact here
    · exact (mem_shortlist s report pos _).mpr (enough.trans (before b hb))
  have more := card_le_card sub
  rw [card_insert_of_notMem omitted, full] at more
  have room := (Nat.le_div_iff_mul_le pos).mpr (capacity s report q)
  omega

/-- Sharpness. Give each block of q workers a different answer.
A partial block cannot supply q supporters. -/
theorem blocks (n : ℕ) {q : ℕ} (pos : 0 < q) :
    (shortlist (range n) (fun i => i / q) q).card = n / q := by
  apply le_antisymm
  · simpa only [card_range] using
      (Nat.le_div_iff_mul_le pos).mpr (capacity (range n) (fun i => i / q) q)
  · rw [← card_range (n / q)]
    apply card_le_card
    intro a ha
    have last := (Nat.le_div_iff_mul_le pos).mp (Nat.succ_le_of_lt (mem_range.mp ha))
    apply (mem_shortlist _ _ pos _).mpr
    have sub : Ico (a*q) ((a+1)*q) ⊆ (range n).filter (fun i => i / q = a) := by
      intro i hi
      obtain ⟨lo, hi⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_le last),
        le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hi))
          ((Nat.le_div_iff_mul_le pos).mpr lo)⟩
    simpa [Nat.card_Ico, Nat.add_mul, votes] using card_le_card sub

/-- For every transcript there is a list of at most k candidates that
includes the truth in every world with at most f wrong replies. The
answer alphabet is unbounded. Only the first n workers are counted. -/
def CanCover (n f k : ℕ) : Prop :=
  ∀ send : ℕ → ℕ, ∃ check : Finset ℕ, check.card ≤ k ∧
    ∀ a, ((range n).filter fun i => send i ≠ a).card ≤ f → a ∈ check

/-- Exact worst-case budget. If every worker could be wrong, no finite
list can include all the possible answers. -/
theorem checks_iff (n f k : ℕ) :
    CanCover n f k ↔ f < n ∧ n / (n - f) ≤ k := by
  by_cases someRight : f < n
  case neg =>
    rw [iff_false_intro someRight, false_and, iff_false]
    intro all
    obtain ⟨check, _, keeps⟩ := all (fun _ => 0)
    have bad : check.sup id + 1 ∈ check := by
      apply keeps
      apply (card_filter_le _ _).trans
      simpa using Nat.le_of_not_gt someRight
    exact (Nat.not_succ_le_self (check.sup id)) (le_sup (f := id) bad)
  rw [and_iff_right someRight]
  have pos := Nat.sub_pos_of_lt someRight
  have need (send : ℕ → ℕ) (check : Finset ℕ) :
      (∀ a, ((range n).filter fun i => send i ≠ a).card ≤ f → a ∈ check) ↔
        shortlist (range n) send (n-f) ⊆ check := by
    simp_rw [compatible, card_range]
    exact covers_iff _ _ pos _
  constructor
  · intro all
    obtain ⟨check, fits, keeps⟩ := all (fun i => i / (n-f))
    rw [← blocks n pos]
    exact (card_le_card ((need _ check).mp keeps)).trans fits
  · intro fits send
    refine ⟨shortlist (range n) send (n-f), ?_, (need _ _).mpr (Subset.refl _)⟩
    exact le_trans ((Nat.le_div_iff_mul_le pos).mpr (capacity _ _ _)) (by simpa)

theorem five_checks (k : ℕ) :
    (CanCover 5 2 k ↔ 1 ≤ k) ∧ (CanCover 5 3 k ↔ 2 ≤ k) ∧
    (CanCover 5 4 k ↔ 5 ≤ k) ∧ ¬ CanCover 5 5 k := by
  simp only [checks_iff]
  omega

end Mettapedia.CognitiveArchitecture.VerifiedTeam
