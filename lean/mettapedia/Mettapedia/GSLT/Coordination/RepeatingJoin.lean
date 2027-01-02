module

public import Mettapedia.GSLT.Coordination.UnnoticedRestart
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Count

/-!
# What a repeating condition has to remember

"Tell me each time there is a build and a review for the same item." Lines come in, and each is one part for one item.
As soon as an item has a line of every part, the condition fires for it, and one line of each part is used up. What is
left over waits for its partners.

* `fired_eq_inf'`: for an item the condition has fired as often as its scarcest part has come. So the order of the lines
  makes no difference (`fired_perm`), and several listeners may divide the items among them (`fired_at_home`).
* `saved_injOn`: if restarts are to go unnoticed, all that waits has to be on record, every line counted. Of two
  different states, some later lines make the condition fire more often in one.
* `saved_infinite`: so no fixed amount of memory is enough once there are two parts. A record that grows while partners
  are missing is no fault of the program that keeps it. A bound has to be part of the condition ("a line waits for a
  day"): no way of storing it as it stands gives one.
* `card_saved`: if at most `n` lines of each part may wait, there are exactly `((n + 1) ^ p - n ^ p) ^ k` values to be
  told apart, for `p` parts and `k` items. For two parts this is `(2 * n + 1) ^ k`. For `n = 1` it is the `3 ^ k` of a
  condition that fires only once (`RevisableIntention.three_per_key`): there a second line of the same kind changes
  nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.RepeatingJoin

open Mettapedia.GSLT.TaskRelativeMemory
open Mettapedia.GSLT.UnnoticedRestart

universe u v m

variable {Item : Type u} {Part : Type v} [DecidableEq Item] [Fintype Part] [DecidableEq Part]

/-- There is one of every part. -/
def Whole (waiting : Part → ℕ) : Prop := ∀ part, waiting part ≠ 0

instance (waiting : Part → ℕ) : Decidable (Whole waiting) := inferInstanceAs (Decidable (∀ _, _))

/-- What waits for an item when this line has come too. -/
def more (waiting : Item → Part → ℕ) (line : Item × Part) (item : Item) (part : Part) : ℕ :=
  waiting item part + if line = (item, part) then 1 else 0

/-- How often a line makes the condition fire for an item: once if there is one of every part now, and else not. -/
def fires (waiting : Item → Part → ℕ) (line : Item × Part) (item : Item) : ℕ :=
  if Whole (more waiting line item) then 1 else 0

/-- A line comes. Where the condition fires, one of every part is used up. -/
def hear (waiting : Item → Part → ℕ) (line : Item × Part) (item : Item) (part : Part) : ℕ :=
  more waiting line item part - fires waiting line item

/-- How often the condition has fired for an item after all these lines. -/
def fired (waiting : Item → Part → ℕ) : List (Item × Part) → Item → ℕ
  | [], _ => 0
  | line :: lines, item => fires waiting line item + fired (hear waiting line) lines item

/-- Nothing waits that could have been used: for every item some part is missing. -/
def Settled (waiting : Item → Part → ℕ) : Prop := ∀ item, ¬ Whole (waiting item)

theorem hear_add_fires (waiting : Item → Part → ℕ) (line : Item × Part) (item : Item) (part : Part) :
    hear waiting line item part + fires waiting line item = more waiting line item part := by
  unfold hear fires
  split_ifs with whole
  · exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (whole part))
  · rfl

theorem Settled.hear {waiting : Item → Part → ℕ} (settled : Settled waiting) (line : Item × Part) :
    Settled (hear waiting line) := by
  intro item whole
  obtain ⟨part, missing⟩ := not_forall.mp (settled item)
  have missing : waiting item part = 0 := not_not.mp missing
  have all : Whole (more waiting line item) := fun other => by
    have left : RepeatingJoin.hear waiting line item other ≠ 0 := whole other
    have := hear_add_fires waiting line item other
    omega
  have once : fires waiting line item = 1 := ite_eq_left all
  have left : RepeatingJoin.hear waiting line item part ≠ 0 := whole part
  have now := hear_add_fires waiting line item part
  unfold more at now
  split_ifs at now <;> omega

/-- What has come is what still waits and what was used. -/
theorem balance (waiting : Item → Part → ℕ) (lines : List (Item × Part)) (item : Item) (part : Part) :
    lines.foldl hear waiting item part + fired waiting lines item = waiting item part + lines.count (item, part) := by
  induction lines generalizing waiting with
  | nil => rfl
  | cons line lines ih =>
    have first := hear_add_fires waiting line item part
    have rest := ih (hear waiting line)
    simp only [List.foldl_cons, fired, List.count_cons, more, beq_iff_eq] at first rest ⊢
    omega

/-- **As often as the scarcest part has come.** -/
theorem fired_eq_inf' [Nonempty Part] {waiting : Item → Part → ℕ} (settled : Settled waiting)
    (lines : List (Item × Part)) (item : Item) :
    fired waiting lines item =
      Finset.univ.inf' Finset.univ_nonempty fun part => waiting item part + lines.count (item, part) := by
  have after : Settled (lines.foldl hear waiting) := by
    clear item
    induction lines generalizing waiting with
    | nil => exact settled
    | cons line lines ih => exact ih (settled.hear line)
  obtain ⟨scarce, none⟩ := not_forall.mp (after item)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun part _ => ?_
    have := balance waiting lines item part
    omega
  · refine (Finset.inf'_le _ (Finset.mem_univ scarce)).trans ?_
    have := balance waiting lines item scarce
    have := not_not.mp none
    omega

/-- In which order the lines come makes no difference. -/
theorem fired_perm [Nonempty Part] {waiting : Item → Part → ℕ} (settled : Settled waiting)
    {lines other : List (Item × Part)} (same : lines.Perm other) (item : Item) :
    fired waiting lines item = fired waiting other item := by
  simp only [fired_eq_inf' settled, same.count_eq]

/-- **Several listeners, every item at home with one of them**: there it fires as often as if one had heard all. -/
theorem fired_at_home [Nonempty Part] {waiting : Item → Part → ℕ} (settled : Settled waiting) {Home : Type*}
    [DecidableEq Home] (home : Item → Home) (lines : List (Item × Part)) (item : Item) :
    fired waiting (lines.filter fun line => home line.1 = home item) item = fired waiting lines item := by
  simp only [fired_eq_inf' settled]
  congr 1
  funext part
  rw [List.count_filter (by simp)]

/-- States that no later line tells apart let the condition fire equally often. -/
theorem fired_congr {s t : Item → Part → ℕ}
    (same : profile (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line) s =
      profile (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line) t)
    (lines : List (Item × Part)) (item : Item) : fired s lines item = fired t lines item := by
  induction lines generalizing s t with
  | nil => rfl
  | cons line lines ih =>
    exact congrArg₂ (· + ·) (congrFun (congrFun (congrFun same []) line) item)
      (ih (profile_step hear (fun line now => fires now line) same line))

/-- **Every count matters**: of two different states, some later lines make the condition fire more often in one. -/
theorem eq_of_profile_eq {s t : Item → Part → ℕ} (hs : Settled s) (ht : Settled t)
    (same : profile (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line) s =
      profile (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line) t) : s = t := by
  funext item part
  obtain ⟨enough, hn⟩ : ∃ n, n = s item part + t item part := ⟨_, rfl⟩
  obtain ⟨lines, hl⟩ : ∃ lines : List (Item × Part), (lines : Multiset (Item × Part)) =
      ∑ other ∈ Finset.univ.erase part, enough • {(item, other)} := ⟨_, Multiset.coe_toList _⟩
  have count (other : Part) : lines.count (item, other) = if other = part then 0 else enough := by
    rw [← Multiset.coe_count, hl, Multiset.count_sum']
    simp [Multiset.count_nsmul, Multiset.count_singleton, Finset.sum_ite_eq, Finset.mem_erase, ite_not]
  have scarce {w : Item → Part → ℕ} (hw : Settled w) (few : w item part ≤ enough) :
      fired w lines item = w item part := by
    have : Nonempty Part := ⟨part⟩
    rw [fired_eq_inf' hw]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ part)).trans (by simp [count])
    · refine Finset.le_inf' _ _ fun other _ => ?_
      rw [count other]
      split_ifs with own
      · simp [own]
      · omega
  rw [← scarce hs (by omega), ← scarce ht (by omega), fired_congr same]

variable {Saved : Type m} {save : (Item → Part → ℕ) → Saved} {start : Saved → Item → Part → ℕ}

/-- **All that waits has to be on record**, every line counted. -/
theorem saved_injOn {occurs : Set (Item → Part → ℕ)} (settled : ∀ s ∈ occurs, Settled s)
    (unnoticed : Unnoticed (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line)
      occurs save start) : Set.InjOn save occurs := by
  intro s hs t ht same
  refine eq_of_profile_eq (settled s hs) (settled t ht) ((unnoticed s hs).symm.trans ?_)
  rw [same]
  exact unnoticed t ht

/-- So no fixed amount of memory is enough for a condition of two parts or more. -/
theorem saved_infinite [Nonempty Item] [Nontrivial Part]
    (unnoticed : Unnoticed (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line)
      {s | Settled s} save start) : (save '' {s | Settled s}).Infinite := by
  refine Set.Infinite.image (saved_injOn (fun _ h => h) unnoticed) ?_
  obtain ⟨here, missing, differ⟩ := exists_pair_ne Part
  refine Set.infinite_of_injective_forall_mem (f := fun n _ part => if part = here then n else 0) ?_ ?_
  · intro m n same
    simpa using congrFun (congrFun same (Classical.arbitrary Item)) here
  · intro n item whole
    exact whole missing (ite_eq_right differ.symm)

/-- The ways to wait for one item with at most `n` lines of each part. For two parts these are `2 * n + 1`. -/
theorem card_waiting (n : ℕ) :
    Fintype.card {waiting : Part → Fin (n + 1) // ∃ part, waiting part = 0} =
      (n + 1) ^ Fintype.card Part - n ^ Fintype.card Part := by
  have none : Fintype.card {waiting : Part → Fin (n + 1) // ∀ part, waiting part ≠ 0} = n ^ Fintype.card Part := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun {_} (x : Fin (n + 1)) => x ≠ 0))]
    simp
  have all := Fintype.card_subtype_compl fun waiting : Part → Fin (n + 1) => ∀ part, waiting part ≠ 0
  rw [none] at all
  simpa using all

/-- **How much that is** if at most `n` lines of each part may wait: so many values have to be told apart. -/
theorem card_saved [Fintype Item] (n : ℕ)
    (unnoticed : Unnoticed (Result := fun _ : Item × Part => Item → ℕ) hear (fun line now => fires now line)
      {s | Settled s ∧ ∀ item part, s item part ≤ n} save start) :
    (save '' {s | Settled s ∧ ∀ item part, s item part ≤ n}).ncard =
      ((n + 1) ^ Fintype.card Part - n ^ Fintype.card Part) ^ Fintype.card Item := by
  let read (waits : Item → {waiting : Part → Fin (n + 1) // ∃ part, waiting part = 0}) : Item → Part → ℕ :=
    fun item part => (waits item).1 part
  have injective : Function.Injective read := fun v w same => funext fun item =>
    Subtype.ext (funext fun part => Fin.ext (congrFun (congrFun same item) part))
  have all : {s | Settled s ∧ ∀ item part, s item part ≤ n} = Set.range read := by
    ext s
    constructor
    · rintro ⟨settled, few⟩
      refine ⟨fun item => ⟨fun part => ⟨s item part, Nat.lt_succ_of_le (few item part)⟩, ?_⟩, rfl⟩
      obtain ⟨part, missing⟩ := not_forall.mp (settled item)
      exact ⟨part, Fin.ext (not_not.mp missing)⟩
    · rintro ⟨waits, rfl⟩
      refine ⟨fun item whole => ?_, fun item part => Nat.le_of_lt_succ ((waits item).1 part).2⟩
      obtain ⟨part, missing⟩ := (waits item).2
      exact whole part (congrArg Fin.val missing)
  have distinct := saved_injOn (occurs := {s | Settled s ∧ ∀ item part, s item part ≤ n}) (fun _ h => h.1) unnoticed
  rw [distinct.ncard_image, all, ← Set.image_univ, injective.injOn.ncard_image,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, card_waiting]

end Mettapedia.GSLT.RepeatingJoin
