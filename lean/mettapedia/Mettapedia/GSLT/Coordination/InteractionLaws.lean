module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Accounts
public import Mettapedia.GSLT.Coordination.InteractionLaws.EachConditionAlone
public import Mettapedia.GSLT.Coordination.InteractionLaws.TakenOnce
public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
public import Mettapedia.GSLT.Coordination.InteractionLaws.RholangReceives
public import Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication
public import Mettapedia.GSLT.Coordination.InteractionLaws.ConstraintHandlingRules
public import Mettapedia.GSLT.Coordination.InteractionLaws.ErlangReceive

/-!
# Laws of interaction

Messages, and those who wait for them, behave alike in systems that were made apart from each other: one message wakes one of
two receivers, a join has all its messages or takes none, an answer and a cancellation exclude each other. These
modules state such laws once, for any state that holds things and any step that says what it takes, reads and makes.
A law asks only for the conditions that it needs, and each condition has a system that lacks it, meets the others, and
breaks the law.

* `Accounts`: the notion (`Interaction`), the conditions, and the two halves of the state equation over a run.
* `EachConditionAlone`: for each condition a system that lacks it alone.
* `TakenOnce`: what the steps of a run can take, together.
* `Uses`: what one step needs, what it leaves, and who can still do what.

| law | theorem | conditions |
|---|---|---|
| of two receivers at most one gets a message; an answer and a cancellation exclude each other | `Interaction.Spends.one_taker`, `Interaction.Spends.never_both` | `Spends` |
| and either receiver can be the one | `Interaction.Open.either_never_both` | `Spends`, `Open` |
| messages and receivers meet in pairs: exactly one of two receivers; one of two messages, and the other stays | `Interaction.meetings`, `Interaction.exactly_one`, `Interaction.one_receiver` | `Spends`, `Leaves`, and no message is left beside a receiver |
| that is so where nothing more happens | `Interaction.Answers.at_rest` | `Answers` |
| a receiver that stays serves each message once | `Interaction.server_serves_all` | `Spends`, `Leaves` |
| a read leaves what it reads, and is in nobody's way | `Interaction.read_stays`, `Interaction.Open.after_reader` | `Finds`, `Leaves`; `Open` |
| a join has all its messages or takes none | `Interaction.Finds.all_there`, `Interaction.Finds.waits` | `Finds` |
| who is no longer possible was overtaken by one who took | `Interaction.Open.overtaken` | `Open`, `Leaves` |
| two takes, or a take and a read, are not met by one thing | `Interaction.Finds.one_use` | `Finds` |
| of alternatives the one whose messages are there | `Interaction.only_alternative` | `Answers`, `Finds` |

## The systems

Each uses the step relation of its own model, and says which conditions it meets.

| system | module | steps | conditions on what steps do | on what can happen |
|---|---|---|---|---|
| `await`, `whenever`, `choose` in a store | `WaitingRules` | `Equivalence.Agents.Fires` | all | `Open` |
| one firing of a `transform` | `WaitingRules` | `ConstraintMultisetRewriting.Step` | all but `FindsEach` | |
| Rholang's receives | `RholangReceives` | `Equivalence.Rholang.RhoRule` | all | `Open` |
| the rho calculus | `RhoCommunication` | `RhoChannelFragment.RhoStep` | all | `Open` |
| Constraint Handling Rules, refined semantics | `ConstraintHandlingRules` | `CHR.Step` | all | where a run ends no rule applies |
| Erlang's `receive`, with a time limit or in a loop | `ErlangReceive` | `ReceiveTimeout`, `Mailbox.selectFirst` | all | `Answers` |

## Where they differ

* Two reads of a `transform` may be met by one atom, two heads of a rule of CHR may not
  (`WaitingRules.transform_reads_may_share`, `ConstraintHandlingRules.heads_are_apart`). This is the condition `FindsEach`.
* Which of several messages is received is open in the rho calculus, in Rholang, in CHR and for waiting rules in a store
  (`RhoCommunication.every_pair`, `RholangReceives.either_receive`, `ConstraintHandlingRules.either_item`,
  `WaitingRules.either_waiting`). In Erlang it is the oldest that is accepted (`ErlangReceive.receives_the_oldest`,
  `ErlangReceive.not_open`). This is the condition `Open`.

Everything here is about models of the languages. That a system's code keeps to its model is another question.
-/

@[expose] public section
