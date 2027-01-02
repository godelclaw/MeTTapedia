module

public import Mettapedia.GSLT.Coordination.ExactlyOnceTake
public import Mettapedia.GSLT.Coordination.CoordinatedAttack
public import Mettapedia.GSLT.Coordination.CrashConsensusImpossibility
public import Mettapedia.GSLT.Coordination.ReplicaMerge
public import Mettapedia.GSLT.Coordination.InvariantConfluence
public import Mettapedia.GSLT.Coordination.HomeLocation
public import Mettapedia.GSLT.Coordination.FencedLeases
public import Mettapedia.GSLT.Coordination.Escrow
public import Mettapedia.GSLT.Coordination.DelegatedBudgets
public import Mettapedia.GSLT.Coordination.Deduplication
public import Mettapedia.GSLT.Coordination.MajorityEpochs
public import Mettapedia.GSLT.Coordination.AtomicCommitBlocking
public import Mettapedia.GSLT.Coordination.AuthorityRoles
public import Mettapedia.GSLT.Coordination.Declarations
public import Mettapedia.GSLT.Coordination.AtomicCommitClass
public import Mettapedia.GSLT.Coordination.Colocation
public import Mettapedia.GSLT.Coordination.DeterministicOrdering
public import Mettapedia.GSLT.Coordination.DispatchEquivalence
public import Mettapedia.GSLT.Coordination.DispatchTiming
public import Mettapedia.GSLT.Coordination.ExactClassifier
public import Mettapedia.GSLT.Coordination.LeaseHandover
public import Mettapedia.GSLT.Coordination.LocatedIdentities
public import Mettapedia.GSLT.Coordination.OwnerFailover
public import Mettapedia.GSLT.Coordination.OwnerFailoverFairness
public import Mettapedia.GSLT.Coordination.OwnerFailoverLiveness
public import Mettapedia.GSLT.Coordination.Sagas
public import Mettapedia.GSLT.Coordination.Liveness.EscrowProgress
public import Mettapedia.GSLT.Coordination.Liveness.FairLeaseService
public import Mettapedia.GSLT.Coordination.ConsensusNumbers
public import Mettapedia.GSLT.Coordination.CrashAmbiguity
public import Mettapedia.GSLT.Coordination.UnnoticedRestart
public import Mettapedia.GSLT.Coordination.RevisableIntention
public import Mettapedia.GSLT.Coordination.RepeatingJoin
public import Mettapedia.GSLT.Coordination.CopiedProgram
public import Mettapedia.GSLT.Coordination.ChangingIntention
public import Mettapedia.GSLT.Coordination.RejoiningIntention
public import Mettapedia.GSLT.Coordination.RejoiningOccurrences
public import Mettapedia.GSLT.Coordination.Notification
public import Mettapedia.GSLT.Coordination.InteractionLaws
public import Mettapedia.GSLT.Coordination.StandingAnswers
public import Mettapedia.GSLT.Coordination.WhoDecides
public import Mettapedia.GSLT.Coordination.Deeds
public import Mettapedia.GSLT.Coordination.HearOrGoOn
public import Mettapedia.GSLT.Coordination.ToldOrCurrent

/-!
# Coordination across locations

Occurrences live at locations; commits are the atomic commits of
`Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits`. These modules say when coordination
cannot be avoided, exactly when it is needed, which mechanisms provide it and what each refines,
and how a region declares the coordination it needs.

## Before any of it: one place, many who wait

* `InteractionLaws`: what holds wherever messages meet those who wait for them: one message goes to one
  receiver, a join has all its messages or takes none, a read is in nobody's way, a message that isn't
  wanted keeps its place, two that exclude each other never both go, a new name is private until it is
  told. Each law from the conditions it needs, for `await` and `transform`, Rholang, the rho calculus,
  Constraint Handling Rules and Erlang's receive.
* `StandingAnswers`: a rule whose condition asks a question, a program that reads and changes the store. When its
  answers still stand at the firing, how that is judged in steps, and when it is as if the question had been
  asked at one moment.

## What cannot be avoided

* `ExactlyOnceTake`: exactly-once take is not monotone, so replicas that only merge cannot compute
  it (from the converse of CALM); under a partition no system is both available and exactly once.
* `CoordinatedAttack`: no deterministic protocol over lossy links reaches agreement on attack, and
  attack is never common knowledge.
* `CrashConsensusImpossibility`: no deterministic protocol solves consensus in an asynchronous
  system in which one process may crash (Fischer, Lynch and Paterson).
* `MajorityEpochs`: owners replaced by majorities are unique per epoch; winner rules need a delay
  bound.
* `AtomicCommitBlocking`: an uncertain participant of two-phase commit cannot decide.

## Exactly when

* `ReplicaMerge`: two commits made concurrently at replicas merge to a legal serial run exactly
  when they do not clash and at most one spoils the other; monotone commits always do.
* `InvariantConfluence`: coordination-free execution keeps an invariant exactly when the
  transactions are invariant confluent; owned scopes need no coordination.
* `Declarations`: the verdict needs the invariant, not only the footprint; count bounds have an
  exact decidable table.

## Whose proposal it is

* `WhoDecides`: agreement does not say whose proposal is taken. Never waiting privileges whoever is
  first, a deadline or a quorum silences whoever is late, and no fixed rule treats all participants
  and all proposals alike. What a draw and a turn can and cannot do about it, why claims that stand
  need no waiting, and why evidence should count without regard to who brings it.
* `Deeds`: a deed names what its planner had read and is done only while that still holds. Of the
  deeds that rest on and write to the same, at most one is ever done; one that falls falls to
  another that got on; names do not matter. What a deed does not name is not protected, and a slow
  planner can fall every time.
* `HearOrGoOn`: a rule that holds a worker back when something came can hear every warning in time and
  still go on among courtesies exactly when the two can be told apart unread. No limited number of
  pauses takes the place of that.
* `ToldOrCurrent`: nobody is held off a file. A session goes on and is told once when what it saw has
  changed; a command's result names what was written while it ran, whoever wrote it. Its picture is never
  old without its knowing. It is held up at most once for each look, each command and each word it is
  sent, and when nobody writes the rule does nothing.

## Mechanisms, each a refinement

* `HomeLocation`: with one home per occurrence and closed predicate queries, every network run is an
  atomic run.
* `FencedLeases`: claim, lease expiry and fenced effect at the owner refine the atomic take; each
  owner step is a commit; no stuck claims; a timely worker completes.
* `Escrow`: shares spent locally refine the central budget; rebalancing by deduplicated transfers.
* `DelegatedBudgets`: a budget handed down a tree of holders that is made during the run: what all
  below a holder can spend, also after the holder has been cut off.
* `Deduplication`: at-least-once delivery with identifiers is exactly once; unknown activities are
  never rerun; content identity is not occurrence identity.
* `AuthorityRoles`: escrow shares are counting permissions, the owner holds the consume right, a
  fencing epoch is a versioned capability (`current_iff_valid`).

## Across owners, and owners that fail

* `AtomicCommitClass`: every atomic commit protocol blocks, over the whole class of protocols.
* `ExactClassifier`: the coordination classifier is exact, and every verdict it gives is
  sufficient.
* `Colocation`: how much must move together for commits across owners to be local; runs with moves
  are atomic runs.
* `DeterministicOrdering`: commits across owners by a deterministic order refine the atomic run.
* `Sagas`: what compensation restores (labels) and what it does not (isolation, identities).
* `LocatedIdentities`: identities qualified by the location that allocates them are fresh without
  coordination.
* `OwnerFailover`, `OwnerFailoverLiveness`, `OwnerFailoverFairness`: majority epochs, state
  transfer and fencing; the chosen log is an executable run; liveness with a stable candidate, and
  from weak fairness.
* `LeaseHandover`: what a new owner does with the leases it inherits.
* `Liveness.FairLeaseService`, `Liveness.EscrowProgress`: every task is eventually done; escrow
  rebalancing makes progress.

## Telling those who wait

* `Notification`: the least that must be told, and the least that must be known of a waiter for it.

## Acting on the world outside

* `CrashAmbiguity`: what must be on record before something is done outside: a mark before the call,
  an outcome with three values, a token of one's own; and what a world that knows the token changes.

## Before and after a restart

* `UnnoticedRestart`: a program that is started again has only what it left behind for itself. What it could do before
  it can still do, or it was saved and the start does not take it up, or it was not saved, and then no start helps; two
  runs are enough to show that. When nobody can tell that there was a restart, however often and wherever it comes, and
  the least that has to be saved for it.
* `RevisableIntention`: an intention that waits for two cues of the same item, once, and may be changed or withdrawn:
  three values for every item have to be saved, and no fewer.
* `RepeatingJoin`: a condition that fires each time there is one of every part. It fires as often as the scarcest part
  has come, and every line that still waits has to be saved, so no fixed amount of memory is enough.
* `CopiedProgram`: what was saved is started twice. Both go on unnoticed, and together they do everything twice. Names
  make it once, but not right; a home for every matter does both.
* `ChangingIntention`: a change of program can preserve an old one-shot intention even across different
  representations. Tests from all admitted states need at most three events. From just the present state
  a bounded test cannot certify all future answers.
* `RejoiningIntention`: what evidence has to be kept when two copies share a registration, and when their reports
  can match the output of one serial run. The answer changes when reports identify which pair completed first.
* `RejoiningOccurrences`: counts suffice for merging one side of a repeating join if its overlap is known.
  With arbitrary overlaps, any sufficient summary distinguishes all occurrence sets.

The refinements here end in an `Executable` sequence of `OccurrenceCommits.Waves`, or for leases
in an atomic take; `OccurrenceCommits.CommitProtocol` lists the runtime models that do.
-/

@[expose] public section
