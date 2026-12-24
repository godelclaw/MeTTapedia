module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.RholangForms

/-!
# Rholang's receives keep the laws of interaction

The steps are the reductions of Rholang's receive forms (`Equivalence.Rholang.RhoRule`): `for (p <- c) P` takes its
message and is done, `for (p <= c) P` takes it and stays, `for (p <<- c) P` leaves it, a join takes one message on each
of its channels, and a `select` goes on with one arm. They are a set of rules on a bag, so all conditions hold
(`rholang_exact`, `rholang_open`), and the laws read:

* where only plain receives `for (p <- c) P` take from the channel `c`, as many messages on `c` meet as many receives
  (`receives_meet_messages`): of two receives on one message exactly one gets it (`one_message`), and one receive on two
  messages gets one, and the other stays (`one_receive`). Which of them is open (`either_receive`);
* a peek leaves the message (`peek_leaves`), and is in the way of nobody (`after_a_peek`);
* a join has all its messages or takes none (`join_waits`);
* a receive that stays serves each message once (`contract_serves_all`);
* of a `select` only the arm whose messages are there goes on (`select_the_arm_there`).

These are laws of the settled forms, a model of the language and not of an interpreter's code. That a join on one channel
twice takes two messages is what these rules say; an implementation may refuse such a join.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.RholangReceives

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids Reduces)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Rholang

universe u v w

variable {Ch Val : Type u} {Pat : Type v} {K : Type w} [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat]
  [DecidableEq K] (sat : Pat → Val → Prop) (body : K → List Val → Multiset (RhoLbl Ch Val Pat K))

/-- The soups of messages and receivers. -/
abbrev soups : Interaction (Multiset (RhoLbl Ch Val Pat K)) (RhoLbl Ch Val Pat K) := ofRules (RhoRule sat body)

/-- Its steps are Rholang's reductions. -/
theorem soups_step_iff {M N : Multiset (RhoLbl Ch Val Pat K)} :
    Reduces (RhoRule sat body) M N ↔ ∃ ρ, (soups sat body).Step M ρ N := ofRules_step_iff _

theorem rholang_exact : (soups sat body).Exact := ofRules_exact _

theorem rholang_open : (soups sat body).Open (RhoRule sat body) := ofRules_open _

variable {sat body}

/-! ## Messages and receives on a channel -/

/-- A message on the channel. -/
def MessageOn (c : Ch) : RhoLbl Ch Val Pat K → Prop
  | .msg c' _ => c' = c
  | .recv _ => False

instance (c : Ch) : DecidablePred (MessageOn (Val := Val) (Pat := Pat) (K := K) c)
  | .msg c' _ => inferInstanceAs (Decidable (c' = c))
  | .recv _ => inferInstanceAs (Decidable False)

/-- `for (p <- c) P`, a plain receive on the channel. -/
def PlainOn (c : Ch) : Recv Ch Pat K → Prop
  | .receipt .linear b [] _ => b.1 = c
  | _ => False

instance (c : Ch) : DecidablePred (PlainOn (Pat := Pat) (K := K) c)
  | .receipt .linear b [] _ => inferInstanceAs (Decidable (b.1 = c))
  | .receipt .linear _ (_ :: _) _ => inferInstanceAs (Decidable False)
  | .receipt .repeated _ _ _ => inferInstanceAs (Decidable False)
  | .receipt .peek _ _ _ => inferInstanceAs (Decidable False)
  | .select _ => inferInstanceAs (Decidable False)

/-- A plain receive on the channel, as an element of the soup. -/
def ReceiveOn (c : Ch) : RhoLbl Ch Val Pat K → Prop
  | .msg _ _ => False
  | .recv r => PlainOn c r

instance (c : Ch) : DecidablePred (ReceiveOn (Val := Val) (Pat := Pat) (K := K) c)
  | .msg _ _ => inferInstanceAs (Decidable False)
  | .recv r => inferInstanceAs (Decidable (PlainOn c r))

/-- The channels that a receiver takes messages from. A peek takes none. -/
def takesFrom : Recv Ch Pat K → List Ch
  | .receipt .linear b bs _ => (b :: bs).map Prod.fst
  | .receipt .repeated b bs _ => (b :: bs).map Prod.fst
  | .receipt .peek _ _ _ => []
  | .select arms => arms.flatMap fun arm => (arm.1 :: arm.2.1).map Prod.fst

omit [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- The messages of some binds on a channel are as many as the binds on it. -/
theorem messages_of_binds (c : Ch) {binds : List (Ch × Pat)} {vals : List Val} (accepts : Accepts sat binds vals) :
    (msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals).countP (MessageOn c) = (binds.map Prod.fst).count c := by
  induction accepts with
  | nil => rfl
  | @cons b x binds vals _ _ ih =>
      have split : msgs (RhoLbl.msg (Pat := Pat) (K := K)) (b :: binds) (x :: vals) =
          RhoLbl.msg b.1 x ::ₘ msgs RhoLbl.msg binds vals := rfl
      rw [split, Multiset.countP_cons, ih, List.map_cons, List.count_cons]
      by_cases same : b.1 = c <;> simp [MessageOn, same]

omit [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
theorem no_receive_in_messages (c : Ch) (binds : List (Ch × Pat)) (vals : List Val) :
    (msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals).countP (ReceiveOn c) = 0 := by
  rw [Multiset.countP_eq_zero]
  intro x member receive
  obtain ⟨bv, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
  exact receive

omit [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- **A step takes as many messages on the channel as plain receives on it**, if whoever takes from the channel is a plain
receive. -/
theorem message_for_receive (c : Ch) {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ)
    (plain : ∀ r, .recv r ∈ ρ.redex → c ∈ takesFrom r → PlainOn c r) :
    ρ.take.countP (MessageOn c) = ρ.take.countP (ReceiveOn c) := by
  cases rule with
  | @linear b bs k vals accepts =>
      change (_ ::ₘ msgs _ _ _).countP _ = (_ ::ₘ msgs _ _ _).countP _
      rw [Multiset.countP_cons, Multiset.countP_cons, messages_of_binds c accepts, no_receive_in_messages]
      have own := plain (.receipt .linear b bs k) (by simp [Rule.redex])
      by_cases takes : c ∈ takesFrom (.receipt .linear b bs k)
      · have here := own takes
        cases bs with
        | nil =>
            have same : b.1 = c := here
            simp [MessageOn, ReceiveOn, PlainOn, same]
        | cons _ _ => exact here.elim
      · have away : ((b :: bs).map Prod.fst).count c = 0 := List.count_eq_zero_of_not_mem takes
        have other : ¬ PlainOn c (.receipt .linear b bs k) := fun here => takes (by
          cases bs with
          | nil => simpa [takesFrom] using (show b.1 = c from here).symm
          | cons _ _ => exact here.elim)
        rw [away]
        simp [MessageOn, ReceiveOn, other]
  | @repeated b bs k vals accepts =>
      change (msgs _ _ _).countP _ = (msgs _ _ _).countP _
      rw [messages_of_binds c accepts, no_receive_in_messages]
      exact List.count_eq_zero_of_not_mem fun takes => plain (.receipt .repeated b bs k) (by simp [Rule.redex]) takes
  | @peek b bs k vals accepts => rfl
  | @select arms b bs k vals member accepts =>
      change (_ ::ₘ msgs _ _ _).countP _ = (_ ::ₘ msgs _ _ _).countP _
      rw [Multiset.countP_cons, Multiset.countP_cons, messages_of_binds c accepts, no_receive_in_messages]
      have away : ((b :: bs).map Prod.fst).count c = 0 := List.count_eq_zero_of_not_mem fun takes =>
        plain (.select arms) (by simp [Rule.redex]) (List.mem_flatMap.mpr ⟨_, member, takes⟩)
      rw [away]
      simp [MessageOn, ReceiveOn, PlainOn]

/-- The firing of a linear receipt. -/
def receives (b : Ch × Pat) (bs : List (Ch × Pat)) (k : K) (vals : List Val) : Rule (RhoLbl Ch Val Pat K) :=
  ⟨.recv (.receipt .linear b bs k) ::ₘ msgs .msg (b :: bs) vals, 0, body k vals, fun _ => false⟩

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
theorem receives_one_needs (c : Ch) (p : Pat) (k : K) (x : Val) :
    (receives (body := body) (c, p) [] k [x]).redex = {.recv (.receipt .linear (c, p) [] k), .msg c x} := by
  simp [receives, Rule.redex, msgs]

/-- What a run on the channel `c` is asked for: whoever takes from it is a plain receive, nothing is possible any more at
the end, and the receives that are left would accept the messages that are left. -/
structure Settled (c : Ch) (steps : List (Rule (RhoLbl Ch Val Pat K))) (N : Multiset (RhoLbl Ch Val Pat K)) : Prop where
  plain : ∀ ρ ∈ steps, ∀ r, .recv r ∈ ρ.redex → c ∈ takesFrom r → PlainOn c r
  rest : ∀ ρ L, ¬ (soups sat body).Step N ρ L
  accepts : ∀ p k x, .recv (.receipt .linear (c, p) [] k) ∈ N → .msg c x ∈ N → sat p x

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
theorem plain_shape {c : Ch} {r : Recv Ch Pat K} (plain : PlainOn c r) :
    ∃ p k, r = .receipt .linear (c, p) [] k := by
  cases r with
  | receipt kind b bs k =>
      cases kind <;> cases bs <;> simp only [PlainOn] at plain
      obtain ⟨c', p⟩ := b
      cases plain
      exact ⟨p, k, rfl⟩
  | select arms => exact plain.elim

variable {c : Ch} {M N : Multiset (RhoLbl Ch Val Pat K)} {steps : List (Rule (RhoLbl Ch Val Pat K))}

theorem Settled.pairs (settled : Settled (sat := sat) (body := body) c steps N) (run : (soups sat body).Run M steps N) :
    ∀ ρ ∈ steps, ρ.take.countP (MessageOn c) = ρ.take.countP (ReceiveOn c) := fun ρ member =>
  message_for_receive c ((ofRules_follows _).run run ρ member) (settled.plain ρ member)

theorem Settled.ends (settled : Settled (sat := sat) (body := body) c steps N) :
    N.countP (MessageOn c) = 0 ∨ N.countP (ReceiveOn c) = 0 := by
  refine (rholang_open sat body).answers.at_rest (t := N) (fun ρ L _ => settled.rest ρ L)
    fun m there message r there' receive => ?_
  cases m with
  | recv _ => exact message.elim
  | msg c' x =>
      cases message
      cases r with
      | msg _ _ => exact receive.elim
      | recv r =>
          obtain ⟨p, k, rfl⟩ := plain_shape receive
          refine ⟨_, RhoRule.linear (b := (c, p)) (bs := []) (k := k) (vals := [x])
            (.cons (settled.accepts p k x there' there) .nil), ?_, fun _ _ => rfl⟩
          have both : ({.recv (.receipt .linear (c, p) [] k), .msg c x} : Multiset (RhoLbl Ch Val Pat K)) ≤ N :=
            (Multiset.le_iff_subset (by simp)).mpr fun y member => by
              rcases Multiset.mem_cons.mp member with rfl | member
              · exact there'
              · rwa [Multiset.mem_singleton.mp member]
          exact (receives_one_needs (body := body) c p k x).le.trans both

/-- **As many messages meet as many receives.** -/
theorem receives_meet_messages (settled : Settled (sat := sat) (body := body) c steps N)
    (run : (soups sat body).Run M steps N) :
    taken (MessageOn c) steps = min (M.countP (MessageOn c) + made (MessageOn c) steps)
      (M.countP (ReceiveOn c) + made (ReceiveOn c) steps) :=
  have exact := rholang_exact sat body
  meetings (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run (settled.pairs run) settled.ends

/-- **One message, and somebody to receive it: exactly one gets it.** -/
theorem one_message (settled : Settled (sat := sat) (body := body) c steps N) (run : (soups sat body).Run M steps N)
    (one : M.countP (MessageOn c) + made (MessageOn c) steps = 1)
    (somebody : 1 ≤ M.countP (ReceiveOn c) + made (ReceiveOn c) steps) :
    taken (MessageOn c) steps = 1 ∧ taken (ReceiveOn c) steps = 1 :=
  have exact := rholang_exact sat body
  exactly_one (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run (settled.pairs run) settled.ends
    one somebody

/-- **One receive, and something to receive: it gets exactly one message, and the others stay.** -/
theorem one_receive (settled : Settled (sat := sat) (body := body) c steps N) (run : (soups sat body).Run M steps N)
    (one : M.countP (ReceiveOn c) + made (ReceiveOn c) steps = 1)
    (something : 1 ≤ M.countP (MessageOn c) + made (MessageOn c) steps) :
    taken (ReceiveOn c) steps = 1 ∧ N.countP (MessageOn c) + 1 = M.countP (MessageOn c) + made (MessageOn c) steps :=
  have exact := rholang_exact sat body
  one_receiver (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run (settled.pairs run) settled.ends
    one something

/-- **A message and a receive that are there can meet**, whichever they are: so each of two receives can get the message,
and each of two messages can be the one that is received. -/
theorem either_receive {p : Pat} {k : K} {x : Val} (accepts : sat p x)
    (there : ({.recv (.receipt .linear (c, p) [] k), .msg c x} : Multiset (RhoLbl Ch Val Pat K)) ≤ M) :
    ∃ N, (soups sat body).Step M (receives (body := body) (c, p) [] k [x]) N :=
  rholang_open sat body (s := M) (RhoRule.linear (b := (c, p)) (bs := []) (k := k) (vals := [x])
    (.cons accepts .nil)) ⟨(receives_one_needs c p k x).le.trans there, fun _ _ => rfl⟩

/-- **And never both**: a message that is there once and isn't sent again is taken by at most one step. -/
theorem never_both {x : Val} (run : (soups sat body).Run M steps N) (one : M.count (.msg c x) ≤ 1)
    (notAgain : ∀ ρ ∈ steps, RhoLbl.msg c x ∉ ρ.make) :
    steps.Pairwise fun ρ ρ' => ¬ (.msg c x ∈ ρ.take ∧ .msg c x ∈ ρ'.take) := by
  have := ((rholang_exact sat body).spends (RhoLbl.msg c x = ·)).one_taker run one
    fun ρ member makes => notAgain ρ member (makes_eq_iff.mp makes)
  simpa only [takes_eq_iff] using this

/-! ## Peeks, joins, contracts, selects -/

/-- **A peek leaves its messages.** -/
theorem peek_leaves {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val} {m : RhoLbl Ch Val Pat K}
    (step : (soups sat body).Step M
      ⟨{.recv (.receipt .peek b bs k)}, msgs .msg (b :: bs) vals, body k vals, fun _ => false⟩ N)
    (peeked : m ∈ msgs RhoLbl.msg (b :: bs) vals) : m ∈ N :=
  read_stays (rholang_exact sat body).finds ((rholang_exact sat body).leaves _) step peeked

/-- **After a peek whoever was ready is still possible**: another peek, or the receive that takes the message. -/
theorem after_a_peek {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val} (accepts : Accepts sat (b :: bs) vals)
    {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ) (ready : ρ.Enabled M)
    (there : (⟨{.recv (.receipt .peek b bs k)}, msgs .msg (b :: bs) vals, body k vals, fun _ => false⟩ :
      Rule (RhoLbl Ch Val Pat K)).Enabled M) (other : .recv (.receipt .peek b bs k) ∉ ρ.redex) :
    ∃ L, (soups sat body).Run M
      [⟨{.recv (.receipt .peek b bs k)}, msgs .msg (b :: bs) vals, body k vals, fun _ => false⟩, ρ] L :=
  (rholang_open sat body).after_reader rule (RhoRule.peek accepts) (rhoRule_positive ρ rule)
    (fun _ _ => (rholang_exact sat body).leaves _) ready there fun _ need taken =>
      other (Multiset.mem_singleton.mp taken ▸ need)

/-- **A join has all its messages, or it waits**, and then it takes none. -/
theorem join_waits {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val} {m : RhoLbl Ch Val Pat K}
    (needs : m ∈ msgs RhoLbl.msg (b :: bs) vals) (missing : m ∉ M) :
    ∀ N, ¬ (soups sat body).Step M (receives (body := body) b bs k vals) N :=
  (rholang_exact sat body).finds.waits (x := m)
    (by simpa [receives, Rule.redex] using Or.inr needs) missing

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- No reduction takes a receive that stays. -/
theorem contract_not_taken {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ) (b : Ch × Pat)
    (bs : List (Ch × Pat)) (k : K) : .recv (.receipt .repeated b bs k) ∉ ρ.take := by
  have none : ∀ (binds : List (Ch × Pat)) (vals : List Val),
      .recv (.receipt .repeated b bs k) ∉ msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals := fun binds vals member => by
    obtain ⟨_, _, same⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
    cases same
  cases rule with
  | linear _ => exact fun member => (Multiset.mem_cons.mp member).elim (fun same => by cases same) (none _ _)
  | repeated _ => exact none _ _
  | peek _ => exact fun member => by cases Multiset.mem_singleton.mp member
  | select _ _ => exact fun member => (Multiset.mem_cons.mp member).elim (fun same => by cases same) (none _ _)

/-- **A receive that stays serves each message once.** `for (p <= c) P` is there and accepts what comes on `c`. Where a run
comes to rest, it is still there, and as many messages on `c` were taken as were there and were sent. -/
theorem contract_serves_all {p : Pat} {k : K} (run : (soups sat body).Run M steps N)
    (there : .recv (.receipt .repeated (c, p) [] k) ∈ M) (rest : ∀ ρ L, ¬ (soups sat body).Step N ρ L)
    (accepts : ∀ x, .msg c x ∈ N → sat p x) :
    .recv (.receipt .repeated (c, p) [] k) ∈ N ∧
      taken (MessageOn c) steps = M.countP (MessageOn c) + made (MessageOn c) steps := by
  have exact := rholang_exact sat body
  refine server_serves_all (exact.spends _) (exact.leaves _) (exact.leaves _) run there
    (fun ρ member => contract_not_taken ((ofRules_follows _).run run ρ member) _ _ _) fun still => ?_
  by_contra some
  obtain ⟨m, there', message⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero some)
  cases m with
  | recv _ => exact message
  | msg c' x =>
      have same : c' = c := message
      rw [same] at there'
      have both : ({.msg c x, .recv (.receipt .repeated (c, p) [] k)} : Multiset (RhoLbl Ch Val Pat K)) ≤ N :=
        (Multiset.le_iff_subset (by simp)).mpr fun y member => by
          rcases Multiset.mem_cons.mp member with rfl | member
          · exact there'
          · rwa [Multiset.mem_singleton.mp member]
      have needs : (⟨msgs .msg [(c, p)] [x], {.recv (.receipt .repeated (c, p) [] k)}, body k [x], fun _ => false⟩ :
          Rule (RhoLbl Ch Val Pat K)).redex = {.msg c x, .recv (.receipt .repeated (c, p) [] k)} := by
        simp [Rule.redex, msgs]
      obtain ⟨L, step⟩ := rholang_open sat body (s := N)
        (RhoRule.repeated (b := (c, p)) (bs := []) (k := k) (vals := [x]) (.cons (accepts x there') .nil))
        ⟨needs.le.trans both, fun _ _ => rfl⟩
      exact rest _ L step

/-- The firing of an arm of a `select`. -/
def selects (arms : List (Arm Ch Pat K)) (b : Ch × Pat) (bs : List (Ch × Pat)) (k : K) (vals : List Val) :
    Rule (RhoLbl Ch Val Pat K) :=
  ⟨.recv (.select arms) ::ₘ msgs .msg (b :: bs) vals, 0, body k vals, fun _ => false⟩

/-- **A `select` goes on with the arm whose messages are there.** If one choice of messages for an arm is there, and each
other lacks something, then it can go on with that one, and with no other. -/
theorem select_the_arm_there {arms : List (Arm Ch Pat K)} {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val}
    (member : (b, bs, k) ∈ arms) (accepts : Accepts sat (b :: bs) vals)
    (ready : (selects (body := body) arms b bs k vals).Enabled M)
    (others : ∀ b' bs' k' vals', (b', bs', k') ∈ arms → Accepts sat (b' :: bs') vals' →
      selects (body := body) arms b' bs' k' vals' ≠ selects (body := body) arms b bs k vals →
        ∃ m ∈ msgs RhoLbl.msg (b' :: bs') vals', m ∉ M) :
    (∃ N, (soups sat body).Step M (selects (body := body) arms b bs k vals) N) ∧
      ∀ σ N, (soups sat body).Step M σ N → .recv (.select arms) ∈ σ.take →
        σ = selects (body := body) arms b bs k vals := by
  have none : ∀ (binds : List (Ch × Pat)) (vals : List Val),
      .recv (.select arms) ∉ msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals := fun binds vals member => by
    obtain ⟨_, _, same⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
    cases same
  have only := only_alternative (alternatives := fun σ => RhoRule sat body σ ∧ .recv (.select arms) ∈ σ.take)
    ((rholang_open sat body).of_le fun _ among => among.1).answers (rholang_exact sat body).finds
    ⟨RhoRule.select member accepts, Multiset.mem_cons_self (RhoLbl.recv (.select arms)) (msgs .msg (b :: bs) vals)⟩ ready fun σ ⟨rule, chosen⟩ differ => ?_
  · exact ⟨only.1, fun σ N step chosen => only.2 σ N ⟨step.1, chosen⟩ step⟩
  cases rule with
  | linear _ => exact absurd chosen fun h => (Multiset.mem_cons.mp h).elim (fun same => by cases same) (none _ _)
  | repeated _ => exact absurd chosen (none _ _)
  | peek _ => exact absurd chosen fun h => by cases Multiset.mem_singleton.mp h
  | @select arms' b' bs' k' vals' member' accepts' =>
      rcases Multiset.mem_cons.mp (show RhoLbl.recv (.select arms) ∈
        RhoLbl.recv (.select arms') ::ₘ msgs RhoLbl.msg (b' :: bs') vals' from chosen) with same | inside
      · cases same
        obtain ⟨m, need, missing⟩ := others b' bs' k' vals' member' accepts' differ
        exact ⟨m, by simpa [Rule.redex] using Or.inr need, missing⟩
      · exact absurd inside (none _ _)

#print axioms rholang_exact
#print axioms receives_meet_messages
#print axioms one_message
#print axioms one_receive
#print axioms either_receive
#print axioms never_both
#print axioms peek_leaves
#print axioms after_a_peek
#print axioms join_waits
#print axioms contract_serves_all
#print axioms select_the_arm_there

end Mettapedia.GSLT.Coordination.InteractionLaws.RholangReceives
