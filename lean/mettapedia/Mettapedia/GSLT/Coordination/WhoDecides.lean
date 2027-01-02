module

public import Mettapedia.GSLT.Coordination.ConsensusNumbers.Framework
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic

/-!
# Who decides

Agreement, validity and progress say that a group decides one of its members' proposals. They do
not say whose. This module asks what a rule must do when no member is to be privileged, neither by
its place nor by its speed.

## Never waiting privileges whoever is first

A wait-free protocol lets each process finish by itself, however long the others stay silent.

* `Protocol.Solves.alone_decides_own`: a process that has decided while running alone from the
  start has decided its own input. This holds for every protocol that solves consensus, over every
  shared object, atomic steps on a space included.
* `Protocol.Solves.first_decides`: from then on every decision of every process is that input.
* `Protocol.Solves.exists_first`: every process has such a run. So for every process there is an
  order of events in which it is a dictator: the inputs of the others change nothing.

Example: three participants compete for each task by one atomic take. The first needs one second,
the others two and three. The first one wins every task.

## Deciding early silences whoever is late

A rule that decides at time `T` reads what is there at `T` (`DecidesBy`).

* `DecidesBy.voice_needs_waiting`: a participant on whose proposal the outcome ever depends has
  finished by `T`.
* `DecidesBy.never_heard`: one who never finishes has no voice under any rule that decides at all.
* `slowest_unheard`: a rule that reads the `m` fastest of more than `m` participants never depends
  on the slowest. A majority is no exception.
* `everyone_heard_iff`: some rule that decides at `T` gives everyone a voice exactly when everyone
  has finished by `T`. Waiting for the slowest is enough, and nothing less is.

## Claims that stand

The two sections above are about one decision by itself. Over many decisions a claim that came too
late for one can stand for the next.

* `wins_le_of_standing`: if each round goes to one with the fewest wins among those whose claims
  stand, then whoever always has a claim standing is never more than one win behind anybody. No
  round has to wait, and speed does not matter.

## No fixed rule is impartial

* `no_impartial_choice`: if two or more participants propose, all different things, then a rule
  that treats all participants alike and all proposals alike chooses none of the proposals.
* `chance_anonymous`, `chance_neutral`, `chance_apart`: a draw among the participants treats all
  of them alike and all proposals alike, and gives each of `n` different proposals the chance
  `1 / n`.
* `Controls.copies_count`: in such a draw one participant against `n` copies of another is left
  with the chance `1 / (n + 1)`. `proposalChance_copies`: in a draw among the different proposals
  copies count for nothing.
* `turns_equal`: under a rotating turn each of `n` participants has the say in exactly `k` of
  `n * k` rounds. `Controls.turns_miss`: this is not enough. If something is at stake only in the
  rounds of one participant, that one decides everything that matters.

## Evidence before chance

What participants have seen can be compared without looking at who they are.

* `Leading`: nobody has seen all that it has seen and more. Somebody always leads
  (`exists_leading`), leading does not depend on names (`leading_comp`), and everybody can lead
  (`everyone_can_lead`). `Controls.turn_ignores_evidence`: a turn alone can pick one who does not
  lead.
* `Controls.ping_makes_leader`: but to have seen more is a privilege as well. Something without
  any bearing on the matter is enough for it.

So it is better to ask what the evidence says than who has it.

* `Unrefuted`: the effects that somebody proposes and nothing seen by anybody refutes.
  `unrefuted_eq_of_pool`: it does not matter who has seen what. `unrefuted_copies`: names and
  copies do not matter. `unrefuted_irrelevant`: what refutes nothing changes nothing.
  `not_mem_unrefuted`: a refutation counts whoever brings it. Chance is needed only between what
  is left.

## Reopening

* `reopenings_le`: if a decision is reopened only by a new observation, it is reopened at most as
  often as there are observations. `Controls.insistence_never_ends`: if an answer to an answer is
  enough, there is no bound.
* `Controls.one_can_block`: where any news reopens, one participant with enough news can put a
  decision off as long as it likes. `reopenings_le_card`: if each may reopen once, there are at
  most as many reopenings as participants. A refutation should need no such permit, or the same
  fact counts from one and not from another.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.ConsensusNumbers.Protocol

/-! ## Never waiting privileges whoever is first -/

section WaitFree

variable {T : ObjectType} {n : ℕ} {V : Type} {P : Protocol T n V}

/-- `C` as it would be if all processes but `i` had started with the input `v`. -/
def withOthers (P : Protocol T n V) (i : Fin n) (v : V) (C : P.Config) : P.Config :=
  ⟨C.obj, fun j => if j = i then C.loc i else P.start j v⟩

@[simp]
theorem withOthers_loc_self (i : Fin n) (v : V) (C : P.Config) :
    (withOthers P i v C).loc i = C.loc i := ite_eq_left rfl

/-- A step of `i` does not see the inputs of the others. -/
theorem withOthers_step {i : Fin n} (v : V) {C D : P.Config} (step : P.Step C i D) :
    P.Step (withOthers P i v C) i (withOthers P i v D) := by
  cases step with
  | decided h => exact .decided (by simpa using h)
  | @fires op s r h fires =>
      have moved : withOthers P i v ⟨s, Function.update C.loc i (P.next i (C.loc i) r)⟩ =
          ⟨s, Function.update (withOthers P i v C).loc i
            (P.next i ((withOthers P i v C).loc i) r)⟩ := by
        ext j
        · rfl
        · by_cases same : j = i
          · subst same; simp [withOthers]
          · simp [withOthers, same]
      rw [moved]
      exact .fires (by simpa using h) fires
  | waits h never => exact .waits (by simpa using h) never

theorem withOthers_run {i : Fin n} (v : V) {k : ℕ} {C D : P.Config}
    (run : P.Run C (List.replicate k i) D) :
    P.Run (withOthers P i v C) (List.replicate k i) (withOthers P i v D) := by
  induction k generalizing C with
  | zero => exact congrArg (withOthers P i v) run
  | succ k ih =>
      obtain ⟨E, step, rest⟩ := run
      exact ⟨_, withOthers_step v step, ih rest⟩

/-- **Alone, a process decides its own input.** -/
theorem Solves.alone_decides_own (S : P.Solves) {x : Fin n → V} {i : Fin n} {k : ℕ}
    {C : P.Config} (run : P.Run (P.initial x) (List.replicate k i) C) {v : V}
    (decided : P.decision C i = some v) : v = x i := by
  have start : withOthers P i (x i) (P.initial x) = P.initial fun _ => x i := by
    ext j
    · rfl
    · by_cases same : j = i
      · subst same; simp [initial]
      · simp [withOthers, initial, same]
  have reach : P.Reach (fun _ => x i) (withOthers P i (x i) C) :=
    ⟨List.replicate k i, start ▸ withOthers_run (x i) run⟩
  have same : P.decision (withOthers P i (x i) C) i = some v := by
    rw [decision_eq_of_loc (withOthers_loc_self i (x i) C)]; exact decided
  obtain ⟨_, own⟩ := S.validity _ _ reach i v same
  exact own.symm

theorem run_keeps_decision {C D : P.Config} {i : Fin n} {v : V} {σ : List (Fin n)}
    (run : P.Run C σ D) (decided : P.decision C i = some v) : P.decision D i = some v := by
  induction σ generalizing C with
  | nil => rw [run]; exact decided
  | cons j σ ih =>
      obtain ⟨E, step, rest⟩ := run
      exact ih rest (step.decision_of_decided decided)

/-- **Whoever is first decides for all.** Once `i` has decided while running alone from the start,
every later decision of every process is the input of `i`. -/
theorem Solves.first_decides (S : P.Solves) {x : Fin n → V} {i : Fin n} {k : ℕ} {C : P.Config}
    (run : P.Run (P.initial x) (List.replicate k i) C) (decided : (P.decision C i).isSome)
    {σ : List (Fin n)} {D : P.Config} (later : P.Run C σ D) {j : Fin n} {w : V}
    (decision : P.decision D j = some w) : w = x i := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp decided
  have own := S.alone_decides_own run hv
  have reach : P.Reach x D := ⟨List.replicate k i ++ σ, (run_append _ _).mpr ⟨C, run, later⟩⟩
  exact (S.agreement x D reach j i w v decision (run_keeps_decision later hv)).trans own

/-- Some step of `i` is always possible: a decided process and a waiting one stay as they are. -/
theorem exists_step (C : P.Config) (i : Fin n) : ∃ D, P.Step C i D := by
  cases act : P.action i (C.loc i) with
  | decide v => exact ⟨C, .decided act⟩
  | invoke op =>
      by_cases can : ∃ s r, T.Fires C.obj op s r
      · obtain ⟨s, r, fires⟩ := can
        exact ⟨_, .fires act fires⟩
      · exact ⟨C, .waits act fun s r fires => can ⟨s, r, fires⟩⟩

/-- **Every process has a run in which it is first**: alone, it decides after finitely many steps,
and what it decides is its own input. -/
theorem Solves.exists_first (S : P.Solves) (x : Fin n → V) (i : Fin n) :
    ∃ k C, P.Run (P.initial x) (List.replicate k i) C ∧ P.decision C i = some (x i) := by
  choose next hnext using fun C : P.Config => exists_step C i
  let c : ℕ → P.Config := fun m => next^[m] (P.initial x)
  have exec : P.Execution (fun _ => i) c := by
    intro m
    show P.Step (next^[m] _) i (next^[m + 1] _)
    rw [Function.iterate_succ_apply']
    exact hnext _
  have runs : ∀ m, P.Run (P.initial x) (List.replicate m i) (c m) := by
    intro m
    induction m with
    | zero => exact rfl
    | succ m ih =>
        rw [List.replicate_succ']
        exact (run_append _ _).mpr ⟨c m, ih, c (m + 1), exec m, rfl⟩
  obtain ⟨m, hm⟩ := S.waitFree x _ c rfl exec i fun N => ⟨N, le_rfl, rfl⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  exact ⟨m, c m, runs m, by rw [hv, S.alone_decides_own (runs m) hv]⟩

end WaitFree

end Mettapedia.GSLT.Coordination.ConsensusNumbers.Protocol

namespace Mettapedia.GSLT.Coordination.WhoDecides

/-! ## Deciding early silences whoever is late -/

section Voice

variable {ι A B : Type*}

/-- The rule reads only the proposals of the members of `S`. -/
def ReadsOnly (S : Set ι) (f : (ι → A) → B) : Prop :=
  ∀ p q, (∀ i ∈ S, p i = q i) → f p = f q

/-- Somewhere the outcome depends on the proposal of `i`. -/
def HasVoice [DecidableEq ι] (f : (ι → A) → B) (i : ι) : Prop :=
  ∃ p a, f (Function.update p i a) ≠ f p

theorem ReadsOnly.mem_of_hasVoice [DecidableEq ι] {S : Set ι} {f : (ι → A) → B}
    (reads : ReadsOnly S f) {i : ι} (voice : HasVoice f i) : i ∈ S := by
  by_contra out
  obtain ⟨p, a, differs⟩ := voice
  exact differs (reads _ _ fun j hj => Function.update_of_ne (fun h : j = i => out (h ▸ hj)) _ _)

/-- A rule that decides at time `T` reads the proposals finished by then. The time `⊤` stands for
a participant that never finishes. -/
def DecidesBy (done : ι → ℕ∞) (T : ℕ) (f : (ι → A) → B) : Prop := ReadsOnly {i | done i ≤ T} f

/-- **A voice needs waiting**: whoever has a voice has finished when the rule decides. -/
theorem DecidesBy.voice_needs_waiting [DecidableEq ι] {done : ι → ℕ∞} {T : ℕ} {f : (ι → A) → B}
    (decides : DecidesBy done T f) {i : ι} (voice : HasVoice f i) : done i ≤ T :=
  ReadsOnly.mem_of_hasVoice decides voice

/-- One who never finishes has no voice under any rule that decides at all. -/
theorem DecidesBy.never_heard [DecidableEq ι] {done : ι → ℕ∞} {T : ℕ} {f : (ι → A) → B}
    (decides : DecidesBy done T f) {i : ι} (never : done i = ⊤) : ¬ HasVoice f i := by
  intro voice
  have := decides.voice_needs_waiting voice
  rw [never, top_le_iff] at this
  exact ENat.natCast_ne_top T this

/-- The `m` fastest: those with fewer than `m` faster ones. -/
def fastest [Fintype ι] (done : ι → ℕ∞) (m : ℕ) : Set ι :=
  {i | (Finset.univ.filter fun j => done j < done i).card < m}

/-- **A quorum silences the slowest.** A rule that reads the `m` fastest of more than `m`
participants never depends on the slowest one. -/
theorem slowest_unheard [Fintype ι] [DecidableEq ι] {done : ι → ℕ∞} {m : ℕ}
    (few : m < Fintype.card ι) {i : ι} (slowest : ∀ j ≠ i, done j < done i) {f : (ι → A) → B}
    (reads : ReadsOnly (fastest done m) f) : ¬ HasVoice f i := by
  intro voice
  have mem : (Finset.univ.filter fun j => done j < done i).card < m := reads.mem_of_hasVoice voice
  have all : (Finset.univ.filter fun j => done j < done i) = Finset.univ.erase i := by
    ext j
    by_cases h : j = i
    · simp [h]
    · simp [h, slowest j h]
  rw [all, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at mem
  omega

/-- **What a voice for everyone costs.** Some rule that always chooses one of the proposals and
decides at `T` gives everyone a voice exactly when everyone has finished by `T`. -/
theorem everyone_heard_iff [DecidableEq ι] [Nonempty ι] [Nontrivial A] {done : ι → ℕ∞} {T : ℕ} :
    (∃ f : (ι → A) → A, (∀ p, f p ∈ Set.range p) ∧ DecidesBy done T f ∧ ∀ i, HasVoice f i) ↔
      ∀ i, done i ≤ T := by
  classical
  constructor
  · rintro ⟨f, -, decides, voice⟩ i
    exact decides.voice_needs_waiting (voice i)
  · intro all
    obtain ⟨a, b, two⟩ := exists_pair_ne A
    let first : ι := Classical.arbitrary ι
    refine ⟨fun p => if ∃ i, p i = b then b else p first, fun p => ?_, fun p q same => ?_,
      fun i => ⟨fun _ => a, b, ?_⟩⟩
    · by_cases h : ∃ i, p i = b
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, by rw [hi]; exact (ite_eq_left ⟨i, hi⟩).symm⟩
      · exact ⟨first, (ite_eq_right h).symm⟩
    · rw [show p = q from funext fun i => same i (all i)]
    · have some : ∃ j, Function.update (fun _ => a) i b j = b := ⟨i, Function.update_self ..⟩
      simp [some, two, two.symm]

end Voice

/-! ## Claims that stand -/

section Standing

variable {ι : Type*} [DecidableEq ι]

/-- How many of the first `r` rounds `i` has won. -/
def wins (winner : ℕ → ι) (r : ℕ) (i : ι) : ℕ :=
  ((Finset.range r).filter fun k => winner k = i).card

theorem wins_succ (winner : ℕ → ι) (r : ℕ) (i : ι) :
    wins winner (r + 1) i = wins winner r i + if winner r = i then 1 else 0 := by
  unfold wins
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp

/-- **Nobody gets ahead of one who waits.** Let the winner of each round have the fewest wins so
far among those whose claims stand. Then whoever has a claim standing in every round is never more
than one win behind anybody. -/
theorem wins_le_of_standing {winner : ℕ → ι} {claims : ℕ → Set ι}
    (fewest : ∀ r, ∀ j ∈ claims r, wins winner r (winner r) ≤ wins winner r j) {i : ι}
    (standing : ∀ r, i ∈ claims r) (r : ℕ) (j : ι) : wins winner r j ≤ wins winner r i + 1 := by
  induction r with
  | zero => simp [wins]
  | succ r ih =>
      have low := fewest r i (standing r)
      rw [wins_succ, wins_succ]
      by_cases won : winner r = j
      · rw [won] at low
        simp only [won, ite_true]
        omega
      · simp only [won, ite_false]
        omega

end Standing

/-! ## No fixed rule is impartial -/

section Impartial

variable {ι A : Type*}

/-- **No fixed rule is impartial.** If at least two participants propose, all different things,
then a rule that treats all participants alike and all proposals alike chooses none of them. -/
theorem no_impartial_choice [Nontrivial ι] {p : ι → A} (apart : Function.Injective p)
    {f : (ι → A) → A} (anonymous : ∀ q (π : Equiv.Perm ι), f (q ∘ π) = f q)
    (neutral : ∀ q (σ : Equiv.Perm A), f (σ ∘ q) = σ (f q)) : f p ∉ Set.range p := by
  classical
  rintro ⟨i, hi⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have same : p ∘ Equiv.swap i j = Equiv.swap (p i) (p j) ∘ p := by
    funext k
    by_cases first : k = i
    · subst first; simp
    · by_cases second : k = j
      · subst second; simp
      · simp [Equiv.swap_apply_of_ne_of_ne first second,
          Equiv.swap_apply_of_ne_of_ne (apart.ne first) (apart.ne second)]
  have fixed : Equiv.swap (p i) (p j) (f p) = f p := by rw [← neutral, ← same, anonymous]
  rw [← hi, Equiv.swap_apply_left] at fixed
  exact hj (apart fixed)

/-- The chance of `a` when one participant is drawn, each with the same chance, and its proposal
taken. -/
def chance [Fintype ι] [DecidableEq A] (p : ι → A) (a : A) : ℚ :=
  (Finset.univ.filter fun i => p i = a).card / Fintype.card ι

/-- **A draw treats all participants alike.** -/
theorem chance_anonymous [Fintype ι] [DecidableEq A] (p : ι → A) (π : Equiv.Perm ι) (a : A) :
    chance (p ∘ π) a = chance p a := by
  unfold chance
  rw [Finset.card_equiv π (t := Finset.univ.filter fun i => p i = a) (by simp)]

/-- **A draw treats all proposals alike.** -/
theorem chance_neutral [Fintype ι] [DecidableEq A] (p : ι → A) (σ : Equiv.Perm A) (a : A) :
    chance (σ ∘ p) (σ a) = chance p a := by
  simp [chance]

/-- Where all propose different things, each proposal has the same chance. -/
theorem chance_apart [Fintype ι] [DecidableEq A] {p : ι → A} (apart : Function.Injective p)
    (i : ι) :
    chance p (p i) = 1 / Fintype.card ι := by
  classical
  have only : (Finset.univ.filter fun j => p j = p i) = {i} := by
    ext j; simp [apart.eq_iff]
  simp [chance, only]

/-- A draw takes proposals only, and any of them can come. -/
theorem chance_pos_iff [Fintype ι] [DecidableEq A] {p : ι → A} {a : A} :
    0 < chance p a ↔ a ∈ Set.range p := by
  unfold chance
  constructor
  · intro some
    by_contra none
    have empty : (Finset.univ.filter fun i => p i = a) = ∅ := by
      ext i; simpa using fun h => none ⟨i, h⟩
    simp [empty] at some
  · rintro ⟨i, rfl⟩
    have here : 0 < (Finset.univ.filter fun j => p j = p i).card :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    have all : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    positivity

/-- The chance of `a` when one of the different proposals is drawn, each with the same chance. -/
def proposalChance [Fintype ι] [DecidableEq A] (p : ι → A) (a : A) : ℚ :=
  if a ∈ Finset.univ.image p then 1 / (Finset.univ.image p).card else 0

/-- **Copies count for nothing in a draw among proposals**: if each member of `κ` repeats some
member of `ι`, and all of `ι` are repeated at least once, every chance stays as it was. For
`κ = ι` this says that the draw treats all participants alike. -/
theorem proposalChance_copies {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq A] (p : ι → A)
    {copyOf : κ → ι} (onto : Function.Surjective copyOf) (a : A) :
    proposalChance (p ∘ copyOf) a = proposalChance p a := by
  have same : Finset.univ.image (p ∘ copyOf) = Finset.univ.image p := by
    ext b; simp [onto.exists]
  simp only [proposalChance, same]

/-- A draw among proposals treats all proposals alike. -/
theorem proposalChance_neutral [Fintype ι] [DecidableEq A] (p : ι → A) (σ : Equiv.Perm A) (a : A) :
    proposalChance (σ ∘ p) (σ a) = proposalChance p a := by
  have same : Finset.univ.image (σ ∘ p) = (Finset.univ.image p).image σ := by
    rw [Finset.image_image]
  simp only [proposalChance, same, Finset.card_image_of_injective _ σ.injective,
    σ.injective.mem_finset_image]

/-- **Turns are equal**: under a rotating turn each of `n` participants has the say in exactly `k`
of `n * k` rounds. -/
theorem turns_equal {n : ℕ} (k : ℕ) (i : Fin n) :
    ((Finset.range (n * k)).filter fun r => r % n = i).card = k := by
  have pos : 0 < n := i.pos
  have count := Nat.count_modEq_card (n * k) pos i
  rw [Nat.count_eq_card_filter_range] at count
  simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mul_div_cancel_left _ pos] using count

end Impartial

/-! ## Evidence before chance -/

section Evidence

variable {ι O : Type*}

/-- Nobody has seen all that `i` has seen and more. -/
def Leading (seen : ι → Finset O) (i : ι) : Prop := ∀ j, ¬ seen i ⊂ seen j

/-- Somebody always leads. -/
theorem exists_leading [Finite ι] [Nonempty ι] (seen : ι → Finset O) : ∃ i, Leading seen i := by
  obtain ⟨i, most⟩ := Finite.exists_max fun i => (seen i).card
  exact ⟨i, fun j more => (Finset.card_lt_card more).not_ge (most j)⟩

/-- **Leading does not depend on names.** -/
theorem leading_comp (seen : ι → Finset O) (π : Equiv.Perm ι) (i : ι) :
    Leading (seen ∘ π) i ↔ Leading seen (π i) :=
  ⟨fun h j => by simpa using h (π.symm j), fun h j => h (π j)⟩

/-- **Everybody can lead**: for each participant there is a state of knowledge in which it alone
leads. -/
theorem everyone_can_lead [DecidableEq ι] [Nonempty O] (i : ι) :
    ∃ seen : ι → Finset O, ∀ j, Leading seen j ↔ j = i := by
  let o : O := Classical.arbitrary O
  refine ⟨Function.update (fun _ => ∅) i {o}, fun j => ⟨fun leads => ?_, ?_⟩⟩
  · by_contra other
    exact leads i (by simp [Function.update_of_ne other])
  · rintro rfl k more
    by_cases same : k = j
    · subst same; exact more.ne rfl
    · simp [Function.update_of_ne same] at more

/-- The effects that somebody proposes and nothing seen by anybody refutes. -/
def Unrefuted {E : Type*} (refutes : O → E → Prop) (seen : ι → Set O) (p : ι → E) : Set E :=
  {e | e ∈ Set.range p ∧ ∀ i, ∀ o ∈ seen i, ¬ refutes o e}

/-- **It does not matter who has seen it**: if all together have seen the same, the same effects
are left. -/
theorem unrefuted_eq_of_pool {E : Type*} (refutes : O → E → Prop) {seen seen' : ι → Set O}
    (p : ι → E) (same : ⋃ i, seen i = ⋃ i, seen' i) :
    Unrefuted refutes seen p = Unrefuted refutes seen' p := by
  have pooled : ∀ s : ι → Set O,
      Unrefuted refutes s p = {e | e ∈ Set.range p ∧ ∀ o ∈ ⋃ i, s i, ¬ refutes o e} := by
    intro s
    ext e
    refine and_congr_right fun _ => ⟨fun all o mem => ?_, fun all i o mem => ?_⟩
    · obtain ⟨i, has⟩ := Set.mem_iUnion.mp mem
      exact all i o has
    · exact all o (Set.mem_iUnion.mpr ⟨i, mem⟩)
  rw [pooled, pooled, same]

/-- **Names and copies do not matter.** -/
theorem unrefuted_copies {κ E : Type*} (refutes : O → E → Prop) (seen : ι → Set O) (p : ι → E)
    {copyOf : κ → ι} (onto : Function.Surjective copyOf) :
    Unrefuted refutes (seen ∘ copyOf) (p ∘ copyOf) = Unrefuted refutes seen p := by
  ext e
  simp only [Unrefuted, Set.mem_ofPred_eq, Function.comp_apply, onto.range_comp, onto.forall]

/-- **What refutes nothing changes nothing.** -/
theorem unrefuted_irrelevant {E : Type*} (refutes : O → E → Prop) (seen more : ι → Set O)
    (p : ι → E) (irrelevant : ∀ i, ∀ o ∈ more i, ∀ e, ¬ refutes o e) :
    Unrefuted refutes (fun i => seen i ∪ more i) p = Unrefuted refutes seen p := by
  ext e
  exact and_congr_right fun _ => ⟨fun all i o has => all i o (Or.inl has),
    fun all i o has => has.elim (all i o) fun extra => irrelevant i o extra e⟩

/-- **A refutation counts whoever brings it.** -/
theorem not_mem_unrefuted {E : Type*} {refutes : O → E → Prop} {seen : ι → Set O} {p : ι → E}
    {i : ι} {o : O} {e : E} (has : o ∈ seen i) (against : refutes o e) :
    e ∉ Unrefuted refutes seen p :=
  fun left => left.2 i o has against

/-- **Each may reopen once**: if every reopening is due to a different participant, there are at
most as many as there are participants. -/
theorem reopenings_le_card [Fintype ι] {m : ℕ} {author : Fin m → ι}
    (once : Function.Injective author) :
    m ≤ Fintype.card ι := by
  simpa using Fintype.card_le_of_injective author once

/-- **Reopening on new evidence ends**: if each reopening brings something not seen before, there
are at most as many as there are observations. -/
theorem reopenings_le {seen : ℕ → Finset O} {all : Finset O} {m : ℕ} (within : seen m ⊆ all)
    (new : ∀ k < m, seen k ⊂ seen (k + 1)) : m ≤ all.card := by
  have grows : ∀ k ≤ m, k ≤ (seen k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro le
        exact (ih (by omega)).trans_lt (Finset.card_lt_card (new k le))
  exact (grows m le_rfl).trans (Finset.card_le_card within)

namespace Controls

/-- **Copies count in a draw among participants**: one participant against `n` copies of another
is left with the chance `1 / (n + 1)`. -/
theorem copies_count (n : ℕ) :
    chance (fun i : Fin (n + 1) => if i = 0 then (1 : Fin 2) else 0) 1 = 1 / (n + 1) := by
  have only : (Finset.univ.filter fun i : Fin (n + 1) =>
      (if i = 0 then (1 : Fin 2) else 0) = 1) = {0} := by
    ext i; by_cases first : i = 0 <;> simp [first]
  rw [chance, only]
  simp

/-- **Turns can miss what matters**: two participants have equally many turns, but if something is
at stake only in the even rounds, participant `0` decides every time. -/
theorem turns_miss : ∀ r, Even r → (⟨r % 2, by omega⟩ : Fin 2) = 0 := by
  rintro r ⟨k, rfl⟩
  ext
  simp only [Fin.val_zero]
  omega

/-- **A turn alone is blind**: it is the turn of participant `0`, and participant `1` has seen all
that `0` has seen and more. -/
theorem turn_ignores_evidence :
    ∃ seen : Fin 2 → Finset ℕ, ¬ Leading seen ⟨0 % 2, by omega⟩ ∧ Leading seen 1 := by
  refine ⟨![∅, {0}], fun leads => leads 1 (by simp), fun j => ?_⟩
  fin_cases j <;> simp

/-- **To have seen more is a privilege too**: nothing that anybody has seen bears on the matter,
and still participant `0` alone leads, because it has seen one thing more. -/
theorem ping_makes_leader :
    ∃ (refutes : ℕ → Fin 2 → Prop) (seen : Fin 2 → Finset ℕ),
      (∀ i, ∀ o ∈ seen i, ∀ e, ¬ refutes o e) ∧ ∀ i, Leading seen i ↔ i = 0 := by
  refine ⟨fun _ _ => False, ![{0}, ∅], fun _ _ _ _ no => no, fun i => ?_⟩
  fin_cases i
  · exact iff_of_true (fun j => by fin_cases j <;> simp) rfl
  · exact iff_of_false (fun leads => leads 0 (by simp)) (by simp)

/-- **Insistence never ends**: two who only answer each other can go on without bound, with
nothing new seen by anybody. -/
theorem insistence_never_ends :
    ∃ exchange : ℕ → Fin 2 × Finset ℕ, ∀ k, (exchange (k + 1)).1 ≠ (exchange k).1 ∧
      (exchange (k + 1)).2 = (exchange k).2 := by
  refine ⟨fun k => (⟨k % 2, by omega⟩, ∅), fun k => ⟨fun h => ?_, rfl⟩⟩
  have := congrArg Fin.val h
  simp only at this
  omega

/-- **One can block**: where any news reopens, one participant alone can reopen as often as it
likes, each time with something not seen before. -/
theorem one_can_block (i : ι) (m : ℕ) :
    ∃ (who : ℕ → ι) (seen : ℕ → Finset ℕ), (∀ k, who k = i) ∧ ∀ k < m, seen k ⊂ seen (k + 1) := by
  refine ⟨fun _ => i, Finset.range, fun _ => rfl, fun k _ => ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.range_mono (Nat.le_succ k), fun same => by simpa using congrArg Finset.card same⟩

end Controls

end Evidence

end Mettapedia.GSLT.Coordination.WhoDecides
