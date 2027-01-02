module

public import Mettapedia.GSLT.Coordination.RevisableIntention

/-!
# Rejoining branches of a one-shot intention

Two copies received different cues for **one agreed revision and destination**.
They can pool evidence before deciding whether to report. Repeating an observation
adds no new support. Withdrawal or a receipt of fulfillment retires the revision.
A new user instruction belongs to a different revision. Each revision has its
own evidence. This model does not resolve conflicting assignments of the same ID.

A report for this contract contains no key, timestamp, or explanation. Under
that restriction `same_iff` gives the least information for future eligibility:
closed, ready, or all the pending halves. The relation is a congruence for
reconciliation. For a fixed plan and two finite branches, `as_if_one_iff`
characterizes exactly when the reports can be explained by some serial order
of those branches. That order need not respect external timestamps.
`set_forgets_which` exhibits the extra information needed by a keyed report. It says nothing about agreement on when to stop collecting
evidence. `cannot_finalise_alone` separates that decision from convergence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Coordination.RejoiningIntention

variable {K : Type}

structure Evidence (K : Type) where
  retired : Prop
  seen : K → Bool → Prop

def pool (x y : Evidence K) : Evidence K :=
  ⟨x.retired ∨ y.retired, fun k b => x.seen k b ∨ y.seen k b⟩

def silent : Evidence K := ⟨False, fun _ _ => False⟩
def close : Evidence K := ⟨True, fun _ _ => False⟩
def one (k : K) (b : Bool) : Evidence K := ⟨False, fun i d => i = k ∧ d = b⟩
def Pair (x : Evidence K) := ∃ k, x.seen k false ∧ x.seen k true
def Due (x : Evidence K) := ¬ x.retired ∧ Pair x

theorem pool_comm (x y : Evidence K) : pool x y = pool y x := by
  simp only [pool, or_comm]

theorem pool_assoc (x y z : Evidence K) : pool (pool x y) z = pool x (pool y z) := by
  simp only [pool, or_assoc]

@[simp] theorem pool_self (x : Evidence K) : pool x x = x := by simp [pool]
@[simp] theorem pool_silent (x : Evidence K) : pool x silent = x := by simp [pool, silent]

theorem closed_stays_closed (x y : Evidence K) (hx : x.retired) : ¬ Due (pool x y) :=
  fun h => h.1 (.inl hx)

/-- Both halves may have been absent from each copy's reports. -/
theorem split_match (k : K) :
    ¬ Due (one k false) ∧ ¬ Due (one k true) ∧ Due (pool (one k false) (one k true)) := by
  simp [one, Due, Pair, pool]

/-- Classifying both copies as "still waiting" loses information. -/
theorem no_merge_of_verdicts (k : K) :
    ¬ ∃ f : Prop → Prop → Prop, ∀ x y : Evidence K, Due (pool x y) ↔ f (Due x) (Due y) := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, both⟩ := split_match k
  have h := (hf _ _).mp both
  rw [propext (iff_of_false b a)] at h
  exact a (by simpa using (hf _ _).mpr h)

/-- For an existing live registration, embed its unmatched lines. -/
def waiting (p : RevisableIntention.Plan K) : Evidence K :=
  ⟨False, fun k b => p.pending k = some b⟩

theorem waiting_has_no_pair (p : RevisableIntention.Plan K) : ¬ Pair (waiting p) := by
  rintro ⟨k, a, b⟩
  exact Bool.false_ne_true (Option.some.inj (a.symm.trans b))

/-- The extra piece needed, characterized entirely by a report query. -/
theorem add_one {x : Evidence K} (live : ¬ x.retired) (pending : ¬ Pair x) (k : K) (b : Bool) :
    Due (pool x (one k (!b))) ↔ x.seen k b := by
  constructor
  · rintro ⟨_, j, h, h'⟩
    change (x.seen j false ∨ j = k ∧ false = (!b)) at h
    change (x.seen j true ∨ j = k ∧ true = (!b)) at h'
    rcases h with a | ⟨rfl, e⟩ <;> rcases h' with c | ⟨f, g⟩
    · exact (pending ⟨j, a, c⟩).elim
    · subst k; cases b <;> simp_all
    · cases b <;> simp_all
    · exact (Bool.false_ne_true (e.trans g.symm)).elim
  · intro h
    refine ⟨fun h' => h'.elim live id, k, ?_⟩
    cases b <;> simp [pool, one, h]

theorem native_cue (p : RevisableIntention.Plan K) (k : K) (b : Bool) :
    Due (pool (waiting p) (one k b)) ↔
      RevisableIntention.report (.cue p.revision k b) (some p) = some p.target := by
  simpa [RevisableIntention.report, waiting] using
    add_one (x := waiting p) id (waiting_has_no_pair p) k (!b)

def Same (x y : Evidence K) : Prop := ∀ more, Due (pool x more) ↔ Due (pool y more)

/-- Minimal distinctions before delivery. A complete pair renders other
halves irrelevant, but a retirement still matters. -/
def SummaryEq (x y : Evidence K) : Prop :=
  (x.retired ↔ y.retired) ∧ (¬ x.retired →
    (Pair x ↔ Pair y) ∧ (¬ Pair x → x.seen = y.seen))

theorem same_iff [Nonempty K] (x y : Evidence K) : Same x y ↔ SummaryEq x y := by
  constructor
  · intro h
    obtain ⟨k⟩ := ‹Nonempty K›
    let done := pool (one k false) (one k true)
    have whole : Pair done := (split_match k).2.2.2
    have test (u : Evidence K) : Due (pool u done) ↔ ¬ u.retired := by
      obtain ⟨j, a, b⟩ := whole
      exact ⟨fun d r => d.1 (.inl r), fun l =>
        ⟨fun e => e.elim l (split_match k).2.2.1, j, .inr a, .inr b⟩⟩
    have same := (test x).symm.trans ((h done).trans (test y))
    refine ⟨not_iff_not.mp same, fun lx => ?_⟩
    have ly := same.mp lx
    have pairs : Pair x ↔ Pair y := by simpa [Due, lx, ly] using h silent
    refine ⟨pairs, fun px => ?_⟩
    funext j b
    exact propext ((add_one lx px j b).symm.trans
      ((h _).trans (add_one ly (mt pairs.mpr px) j b)))
  · rintro ⟨r, parts⟩ more
    by_cases closed : x.retired
    · exact iff_of_false (closed_stays_closed _ _ closed) (closed_stays_closed _ _ (r.mp closed))
    obtain ⟨pairs, seen⟩ := parts closed
    by_cases full : Pair x
    · have stay (a : Evidence K) (ha : Pair a) : Pair (pool a more) := by
        obtain ⟨k, f, t⟩ := ha
        exact ⟨k, .inl f, .inl t⟩
      simp only [Due, stay x full, stay y (pairs.mp full), and_true]
      simp only [pool, r]
    · simp only [Due, Pair, pool, seen full, r]

theorem congruent {x y : Evidence K} (same : Same x y) (z : Evidence K) :
    Same (pool x z) (pool y z) := by
  intro more
  rw [pool_assoc, pool_assoc]
  exact same _

/-- Impossible to decide from one's own closed prefix if an unseen branch can
still withdraw the promise. Eventual convergence cannot take an action back. -/
theorem cannot_finalise_alone {x : Evidence K} (ready : Due x) :
    ¬ ∃ send : Prop, ∀ y : Evidence K, send ↔ Due (pool x y) := by
  rintro ⟨send, h⟩
  have fire := (h silent).mpr (by simpa using ready)
  exact ((h close).mp fire).1 (.inr trivial)

/-! ## Two histories of the same registration -/

open RevisableIntention (Plan State Input report step)
variable [DecidableEq K]

/-- Everything said while events come in. -/
def said : State K → List (Input K) → List String
  | _, [] => []
  | s, e :: w => (report e s).toList ++ said (step s e) w

def NoStart (w : List (Input K)) : Prop := ∀ r t, Input.start r t ∉ w

omit [DecidableEq K] in
theorem NoStart.tail {e : Input K} {w : List (Input K)} (h : NoStart (e :: w)) : NoStart w :=
  fun r t m => h r t (List.mem_cons_of_mem _ m)

theorem said_append (s : State K) (u v : List (Input K)) :
    said s (u ++ v) = said s u ++ said (u.foldl step s) v := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih => simp [said, ih]

theorem none_stays (w : List (Input K)) (h : NoStart w) :
    w.foldl step none = none ∧ said none w = [] := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons e w ih =>
    have := ih h.tail
    cases e with
    | start r t => exact (h r t (by simp)).elim
    | withdraw r => simpa [said, report, step] using this
    | cue r k b => simpa [said, report, step] using this
    | unrelated => simpa [said, report, step] using this

theorem run_cases (w : List (Input K)) (h : NoStart w) (p : Plan K) :
    (w.foldl step (some p) = none ∧
      (said (some p) w = [p.target] ∨ said (some p) w = [] ∧ Input.withdraw p.revision ∈ w)) ∨
    (said (some p) w = [] ∧ Input.withdraw p.revision ∉ w) := by
  induction w generalizing p with
  | nil => exact .inr ⟨rfl, by simp⟩
  | cons e w ih =>
    have stop := none_stays w h.tail
    cases e with
    | start r t => exact (h r t (by simp)).elim
    | unrelated => simpa [said, report, step] using ih h.tail p
    | withdraw r =>
      by_cases eq : r = p.revision
      · subst eq; left; simp [said, report, step, stop]
      · simpa [said, report, step, eq, Ne.symm eq] using ih h.tail p
    | cue r k b =>
      by_cases eq : r = p.revision
      · subst eq
        by_cases full : p.pending k = some (!b)
        · left; simp [said, report, step, full, stop]
        · simpa [said, report, step, full] using
            ih h.tail {p with pending := Function.update p.pending k (some b)}
      · simpa [said, report, step, eq] using ih h.tail p

/-- What a copy knows when the two meet again: the plan's halves and its own, a
withdrawal it heard, or its own receipt. -/
def learnt (p : Plan K) (w : List (Input K)) : Evidence K :=
  ⟨Input.withdraw p.revision ∈ w ∨ said (some p) w ≠ [],
   fun k b => p.pending k = some b ∨ Input.cue p.revision k b ∈ w⟩

open Classical in
/-- Without a withdrawal the order in which the cues came does not matter. -/
theorem said_eq (w : List (Input K)) (h : NoStart w) (p : Plan K)
    (on : Input.withdraw p.revision ∉ w) :
    said (some p) w = if Pair (learnt p w) then [p.target] else [] := by
  induction w generalizing p with
  | nil =>
    have : ¬ Pair (learnt p []) := by
      simpa [Pair, learnt, waiting] using waiting_has_no_pair p
    simp [said, this]
  | cons e w ih =>
    have same (q : Plan K) (hq : q.revision = p.revision) (ht : q.target = p.target)
        (hs : ∀ k b, (q.pending k = some b ∨ Input.cue p.revision k b ∈ w) ↔
          (p.pending k = some b ∨ Input.cue p.revision k b ∈ e :: w)) :
        said (some q) w = if Pair (learnt p (e :: w)) then [p.target] else [] := by
      rw [ih h.tail q (by rw [hq]; exact fun m => on (List.mem_cons_of_mem _ m)), ht]
      have : Pair (learnt q w) ↔ Pair (learnt p (e :: w)) := by
        simp only [Pair, learnt, hq, hs]
      simp only [this]
    cases e with
    | start r t => exact (h r t (by simp)).elim
    | unrelated => simpa [said, report, step] using same p rfl rfl (by simp)
    | withdraw r =>
      have ne : r ≠ p.revision := by rintro rfl; exact on (by simp)
      simpa [said, report, step, Ne.symm ne] using same p rfl rfl (by simp)
    | cue r k b =>
      by_cases eq : r = p.revision
      · subst eq
        by_cases full : p.pending k = some (!b)
        · have : Pair (learnt p (.cue p.revision k b :: w)) := by
            refine ⟨k, ?_⟩; cases b <;> simp_all [learnt]
          simp [said, report, step, full, (none_stays w h.tail).2, this]
        · have := same {p with pending := Function.update p.pending k (some b)} rfl rfl (by
            intro j d
            by_cases jk : j = k
            · subst jk
              have : p.pending j = some d → d = b := by
                intro hd; cases d <;> cases b <;> simp_all
              simp only [Function.update_self, Option.some.injEq, List.mem_cons,
                Input.cue.injEq, true_and]
              grind
            · simp [jk])
          simpa [said, report, step, full] using this
      · simpa [said, report, step, eq] using same p rfl rfl (by simp [Ne.symm eq])

open Classical in
/-- Said in all: by each copy alone, and by the one they become. -/
noncomputable def inAll (p : Plan K) (u v : List (Input K)) : List String :=
  said (some p) u ++ said (some p) v ++
    if Due (pool (learnt p u) (learnt p v)) then [p.target] else []

/-- Equality of the report list with one serial execution. No external
order is imposed on the two branches. This says nothing about the time at
which the output was issued or the state after the last report. -/
theorem as_if_one_iff (p : Plan K) (u v : List (Input K)) (hu : NoStart u) (hv : NoStart v) :
    (∃ w, NoStart w ∧ (w = u ++ v ∨ w = v ++ u) ∧ said (some p) w = inAll p u v) ↔
      said (some p) u = [] ∨ said (some p) v = [] := by
  have huv : NoStart (u ++ v) := fun r t m => (List.mem_append.mp m).elim (hu r t) (hv r t)
  have hvu : NoStart (v ++ u) := fun r t m => (List.mem_append.mp m).elim (hv r t) (hu r t)
  constructor
  · rintro ⟨w, hw, _, eq⟩
    by_contra both
    push Not at both
    have a := (run_cases u hu p).resolve_right (fun h => both.1 h.1)
    have b := (run_cases v hv p).resolve_right (fun h => both.2 h.1)
    have a := a.2.resolve_right (fun h => both.1 h.1)
    have b := b.2.resolve_right (fun h => both.2 h.1)
    have short : (said (some p) w).length ≤ 1 := by
      rcases run_cases w hw p with ⟨_, h | h⟩ | h <;> simp [h]
    rw [eq] at short
    simp [inAll, a, b] at short
  · intro quiet
    by_cases su : said (some p) u = []
    · by_cases sv : said (some p) v = []
      · by_cases ou : Input.withdraw p.revision ∈ u
        · refine ⟨_, huv, .inl rfl, ?_⟩
          have fin := ((run_cases u hu p).resolve_right fun h => h.2 ou).1
          simp [said_append, fin, (none_stays v hv).2, su, sv, inAll, Due, pool, learnt, ou]
        · by_cases ov : Input.withdraw p.revision ∈ v
          · refine ⟨_, hvu, .inr rfl, ?_⟩
            have fin := ((run_cases v hv p).resolve_right fun h => h.2 ov).1
            simp [said_append, fin, (none_stays u hu).2, su, sv, inAll, Due, pool, learnt, ov]
          · refine ⟨_, huv, .inl rfl, ?_⟩
            have key := said_eq _ huv p (by simp [ou, ov])
            have : Due (pool (learnt p u) (learnt p v)) ↔ Pair (learnt p (u ++ v)) := by
              simp only [Due, Pair, pool, learnt, su, sv, ou, ov, List.mem_append]
              simp only [ne_eq, not_true_eq_false, or_self, not_false_eq_true, true_and]
              grind
            by_cases d : Pair (learnt p (u ++ v))
            · simp [key, inAll, su, sv, d, this.mpr d]
            · simp [key, inAll, su, sv, d, mt this.mp d]
      · refine ⟨_, hvu, .inr rfl, ?_⟩
        have fin := (run_cases v hv p).resolve_right (fun h => sv h.1)
        simp [said_append, fin.1, (none_stays u hu).2, su, inAll, Due, pool, learnt, sv]
    · have sv := quiet.resolve_left su
      refine ⟨_, huv, .inl rfl, ?_⟩
      have fin := (run_cases u hu p).resolve_right (fun h => su h.1)
      simp [said_append, fin.1, (none_stays v hv).2, sv, inAll, Due, pool, learnt, su]

/-- Each case occurs: one half each (said once, after meeting), one copy called off
(never said), both with both halves (said twice: the only exception). -/
theorem cases_occur : let p : Plan Unit := ⟨1, "desk", fun _ => none⟩
    let l := Input.cue (K := Unit) 1 () false
    let r := Input.cue (K := Unit) 1 () true
    said (some p) [l] = [] ∧ said (some p) [r] = [] ∧ said (some p) [l, r] = ["desk"] ∧
    said (some p) [.withdraw 1, l, r] = [] := by decide

omit [DecidableEq K] in
/-- Deciding alone is safe exactly when the matter is closed. -/
theorem final_iff [Nonempty K] (x : Evidence K) :
    (∃ send : Prop, ∀ y, send ↔ Due (pool x y)) ↔ x.retired := by
  constructor
  · rintro ⟨send, h⟩
    by_contra live
    obtain ⟨k⟩ := ‹Nonempty K›
    have yes := (h (pool (one k false) (one k true))).mpr
      ⟨by simp [pool, one, live], k, by simp [pool, one]⟩
    exact ((h close).mp yes).1 (.inr trivial)
  · exact fun hx => ⟨False, fun y => iff_of_false id (closed_stays_closed x y hx)⟩

/-- A listener whose report identifies the first matched key. -/
def firstKey : (Bool → Bool → Bool) → List (Bool × Bool) → Option Bool
  | _, [] => none
  | seen, (k, b) :: w =>
    if seen k (!b) then some k else firstKey (fun i d => seen i d || (i == k && d == b)) w

/-- Two copies, each with one half of both pairs. In every order that respects both
copies the first key completes first. The pooled set has both pairs complete and no
longer says which. -/
theorem set_forgets_which :
    let u := [(false, false), (true, false)]
    let v := [(false, true), (true, true)]
    ∀ w ∈ (u ++ v).permutations', u.Sublist w → v.Sublist w →
      firstKey (fun _ _ => false) w = some false := by decide

end Mettapedia.GSLT.Coordination.RejoiningIntention
