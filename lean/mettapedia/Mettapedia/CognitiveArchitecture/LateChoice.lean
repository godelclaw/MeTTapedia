module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How much work must overlap before a late choice?

One of a finite set of jobs will be requested. An early observation
narrows down the possibilities. The exact job becomes known with a
fixed number of ticks left. A prepared unit of work is retained, and
different jobs cannot share work. Each worker supplies one unit per
tick. Jobs may pause and move between workers at no cost, but one job
cannot use two workers at the same time. After the decision one worker
is available to finish the selected job.

The schedule below is the discrete form of McNaughton's wrap-around
rule. It gives a deterministic witness for each feasible observation.
-/

@[expose] public section

namespace Mettapedia.CognitiveArchitecture.LateChoice

open Finset
set_option autoImplicit false

variable {W T : Type*}

/-- Units are interchangeable reservations. Their time order determines
the order in which the job advances. -/
abbrev Units (prep : W → ℕ) := Σ i, Fin (prep i)

/-- Distinct reservations cannot occupy one slot. Two reservations
for the same job must also use distinct times. -/
def Fits (prep : W → ℕ) (workers early : ℕ) : Prop :=
  ∃ slot : Units prep → Fin workers × Fin early, Function.Injective slot ∧
    ∀ i, Function.Injective (fun j => (slot ⟨i, j⟩).2)

section Pack

variable [Fintype W] (prep : W → ℕ) (rank : W ↪ ℕ)

private def offset (i : W) : ℕ :=
  ∑ j ∈ univ.filter (fun j => rank j < rank i), prep j

private def position (x : Units prep) : ℕ := offset prep rank x.1 + x.2.val

private theorem past_end (i : W) (s : Finset W)
    (hi : i ∈ s) (sub : ∀ j, rank j < rank i → j ∈ s) :
    offset prep rank i + prep i ≤ ∑ j ∈ s, prep j := by
  classical
  let before := univ.filter (fun j => rank j < rank i)
  have incl : insert i before ⊆ s := by
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact hi
    · exact sub j (mem_filter.mp h).2
  rw [Nat.add_comm, show offset prep rank i = ∑ j ∈ before, prep j from rfl,
    ← sum_insert (by simp [before] : i ∉ before)]
  exact sum_le_sum_of_subset incl

private theorem ordered (x y : Units prep) (lt : rank x.1 < rank y.1) :
    position prep rank x < position prep rank y := by
  have bound : offset prep rank x.1 + prep x.1 ≤ offset prep rank y.1 :=
    past_end prep rank x.1 _ (by simp [lt]) (by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, lt_trans hj lt⟩)
  exact lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (bound.trans (Nat.le_add_right _ _))

private theorem unique_position : Function.Injective (position prep rank) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  rcases lt_trichotomy (rank i) (rank k) with lt | same | gt
  · exact False.elim ((ordered prep rank ⟨i,j⟩ ⟨k,l⟩ lt).ne eq)
  · obtain rfl := rank.injective same
    have e : j = l := Fin.ext (Nat.add_left_cancel eq)
    rw [e]
  · exact False.elim ((ordered prep rank ⟨k,l⟩ ⟨i,j⟩ gt).ne eq.symm)

theorem fits_iff (workers early : ℕ) :
    Fits prep workers early ↔
      (∀ i, prep i ≤ early) ∧ ∑ i, prep i ≤ workers * early := by
  constructor
  · rintro ⟨slot, hinj, serial⟩
    constructor
    · intro i
      simpa using Fintype.card_le_of_injective _ (serial i)
    · simpa [Units, Fintype.card_sigma] using Fintype.card_le_of_injective slot hinj
  · rintro ⟨serial, capacity⟩
    let rank : W ↪ ℕ := (Fintype.equivFin W).toEmbedding.trans Fin.valEmbedding
    let pos := position prep rank
    have within (x : Units prep) : pos x < workers * early :=
      lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _)
        ((past_end prep rank x.1 univ (mem_univ _) (fun _ _ => mem_univ _)).trans capacity)
    have time (x : Units prep) : 0 < early :=
      lt_of_le_of_lt (Nat.zero_le _) (x.2.isLt.trans_le (serial x.1))
    let slot : Units prep → Fin workers × Fin early := fun x =>
      (⟨pos x / early, (Nat.div_lt_iff_lt_mul (time x)).mpr (within x)⟩,
       ⟨pos x % early, Nat.mod_lt _ (time x)⟩)
    refine ⟨slot, ?_, ?_⟩
    · have decode (x : Units prep) : (slot x).2.val + early * (slot x).1.val = pos x :=
        Nat.mod_add_div _ _
      intro x y eq
      apply unique_position prep rank
      change pos x = pos y
      rw [← decode x, eq, decode]
    · intro i j k eq
      have h : offset prep rank i + j.val ≡ offset prep rank i + k.val [MOD early] :=
        congrArg Fin.val eq
      exact Fin.ext ((Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt
        (j.isLt.trans_le (serial i)) (k.isLt.trans_le (serial i)))

end Pack

/-- The same early schedule must work for all jobs with the same tag.
The late choice resolves the remaining uncertainty. -/
def Ready (tag : W → T) (cost : W → ℕ) (workers early late : ℕ) : Prop :=
  ∀ t, ∃ prep, Fits prep workers early ∧ ∀ i, tag i = t → cost i ≤ prep i + late

variable [Fintype W] [DecidableEq T]

/-- Every job must be short enough to finish on its own. Within each
class, the sum of the work that cannot wait must fit before the cue. -/
theorem ready_iff (tag : W → T) (cost : W → ℕ) (workers early late : ℕ) :
    Ready tag cost workers early late ↔
      (∀ i, cost i ≤ early + late) ∧
      ∀ t, (∑ i ∈ univ.filter (fun i => tag i = t), (cost i - late)) ≤ workers * early := by
  constructor
  · intro ready
    constructor
    · intro i
      obtain ⟨p, fit, h⟩ := ready (tag i)
      exact (h i rfl).trans (Nat.add_le_add_right (((fits_iff ..).mp fit).1 i) late)
    · intro t
      obtain ⟨p, fit, h⟩ := ready t
      refine le_trans (sum_le_sum (g := p) (fun i hi =>
        Nat.sub_le_iff_le_add.mpr (h i (mem_filter.mp hi).2))) ?_
      exact (sum_le_sum_of_subset (filter_subset _ univ)).trans ((fits_iff ..).mp fit).2
  · rintro ⟨short, enough⟩ t
    let prep := fun i => if tag i = t then cost i - late else 0
    refine ⟨prep, (fits_iff ..).mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      unfold prep
      split
      · exact Nat.sub_le_iff_le_add.mpr (short i)
      · exact Nat.zero_le _
    · simpa only [prep, ← sum_filter] using enough t
    · intro i eq
      simpa [prep, eq] using (Nat.sub_le_iff_le_add.mp (le_refl (cost i - late)))

/-- For equal jobs, each early signal covers at most this many possible
requests. The floor matters because jobs are separate. -/
theorem equal_jobs (tag : W → T) (workers early late work : ℕ)
    (must_start : late < work) (short : work ≤ early + late) :
    Ready tag (fun _ => work) workers early late ↔
    ∀ t, (univ.filter fun i => tag i = t).card ≤ workers * early / (work - late) := by
  rw [ready_iff, and_iff_right (fun _ => short)]
  apply forall_congr'
  intro t
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt must_start), sum_const, Nat.nsmul_eq_mul]

/-- An informed sender chooses the early signal. Its alphabet can
trade exactly against the number of simultaneous workers. -/
theorem messages_iff (W : Type*) [Fintype W] (messages workers early late work : ℕ)
    (must_start : late < work) (short : work ≤ early + late) :
    (∃ send : W → Fin messages, Ready send (fun _ => work) workers early late) ↔
      Fintype.card W ≤ messages * (workers * early / (work - late)) := by
  let k := workers * early / (work - late)
  constructor
  · rintro ⟨send, ready⟩
    have cells := (equal_jobs send workers early late work must_start short).mp ready
    have h := sum_le_sum (s := univ) (fun t _ => cells t)
    rw [sum_card_fiberwise_eq_card_filter, sum_const, Nat.nsmul_eq_mul] at h
    simpa using h
  · intro bound
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := W) (β := Fin messages × Fin k) (by simpa [k] using bound)
    let send := fun i => (e i).1
    refine ⟨send, (equal_jobs send workers early late work must_start short).mpr ?_⟩
    intro t
    let place : { i // send i = t } → Fin k := fun i => (e i.val).2
    have inj : Function.Injective place := by
      intro i j h
      exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) h))
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_le_of_injective place inj

/-- Two jobs of two ticks each. One tick of advance notice, then
one tick to finish. Either two workers or one early bit suffices. -/
theorem bit_or_worker :
    (¬ Ready (fun _ : Bool => ()) (fun _ => 2) 1 1 1) ∧
    Ready (fun _ : Bool => ()) (fun _ => 2) 2 1 1 ∧
    Ready (fun i : Bool => i) (fun _ => 2) 1 1 1 := by
  simp only [ready_iff]
  decide

/-! ## Carrying completed work

Consider one information class, with no further clue until the late
choice. A sender can pass already completed units of any job. They
are usable immediately and consume no early ticks. If importing them
takes time, use the early budget left after import.
-/

omit [Fintype W] in
private theorem fill (s : Finset W) (limit : W → ℕ) (k : ℕ) :
    ∃ take : W → ℕ, (∀ i, take i ≤ limit i) ∧
      ∑ i ∈ s, take i = min k (∑ i ∈ s, limit i) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨limit, fun _ => le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f, bound, sum⟩ := ih (k - limit a)
    let g := fun i => if i = a then min k (limit a) else f i
    refine ⟨g, ?_, ?_⟩
    · intro i
      by_cases h : i = a <;> simp [g, h, bound]
    · have eq : ∑ i ∈ s, g i = ∑ i ∈ s, f i := by
        apply sum_congr rfl
        intro i hi
        have ne : i ≠ a := by rintro rfl; exact ha hi
        simp [g, ne]
      rw [sum_insert ha, sum_insert ha, eq, sum, show g a = min k (limit a) by simp [g]]
      omega

/-- A common handoff pays only for usable progress, once per job.
The budget counts units of completed work, irrespective of byte size. -/
def WithProgress (cost : W → ℕ) (workers early late budget : ℕ) : Prop :=
  ∃ credit : W → ℕ, (∀ i, credit i ≤ cost i) ∧ ∑ i, credit i ≤ budget ∧
    Ready (fun _ : W => ()) (fun i => cost i - credit i) workers early late

/-- Exact minimum transferable work. The same saved unit can address a
per-job shortfall and a total capacity shortfall, so take their maximum. -/
theorem progress_iff (cost : W → ℕ) (workers early late budget : ℕ) :
    WithProgress cost workers early late budget ↔
      max (∑ i, (cost i - late - early))
        ((∑ i, (cost i - late)) - workers * early) ≤ budget := by
  let demand := fun i => cost i - late
  rw [max_le_iff]
  constructor
  · rintro ⟨credit, _, paid, ready⟩
    obtain ⟨short, fits⟩ := (ready_iff ..).mp ready
    have cap : ∑ i, (cost i - credit i - late) ≤ workers * early := by
      simpa using fits ()
    constructor
    · exact le_trans (sum_le_sum (fun i _ => by have := short i; omega)) paid
    · have h : ∑ i, demand i ≤ (∑ i, (cost i - credit i - late)) + ∑ i, credit i := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro i _
        unfold demand
        omega
      change ∑ i, demand i - workers * early ≤ budget
      omega
  · rintro ⟨individual, total⟩
    let limit := fun i => min early (demand i)
    obtain ⟨take, bound, amount⟩ := fill univ limit (workers * early)
    let credit := fun i => demand i - take i
    have diff (i : W) : cost i - credit i - late = take i := by
      rw [Nat.sub_right_comm]
      exact Nat.sub_sub_self ((bound i).trans (Nat.min_le_right _ _))
    refine ⟨credit, fun i => (Nat.sub_le _ _).trans (Nat.sub_le _ _), ?_, ?_⟩
    · have paid : ∑ i, credit i + ∑ i, take i = ∑ i, demand i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun i _ => Nat.sub_add_cancel ((bound i).trans (Nat.min_le_right _ _)))
      have available : ∑ i, (cost i - late - early) + ∑ i, limit i = ∑ i, demand i := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold limit demand
        omega
      change ∑ i, demand i - workers * early ≤ budget at total
      omega
    · rw [ready_iff]
      constructor
      · intro i
        exact Nat.sub_le_iff_le_add.mp ((diff i).le.trans ((bound i).trans (Nat.min_le_left _ _)))
      · intro _
        simp_rw [diff]
        exact (sum_le_sum_of_subset (filter_subset _ univ)).trans
          (amount.le.trans (Nat.min_le_left _ _))

/-- Even perfect advance information cannot run three serial ticks in
two. Retaining one tick per job makes the same deadline attainable
without knowing which job will be needed. -/
theorem information_cannot_replace_work :
    (¬ Ready (fun i : Bool => i) (fun _ => 3) 2 1 1) ∧
    (∀ budget, WithProgress (fun _ : Bool => 3) 2 1 1 budget ↔ 2 ≤ budget) := by
  constructor
  · rw [ready_iff]
    decide
  · intro budget
    rw [progress_iff]
    simp

end Mettapedia.CognitiveArchitecture.LateChoice
