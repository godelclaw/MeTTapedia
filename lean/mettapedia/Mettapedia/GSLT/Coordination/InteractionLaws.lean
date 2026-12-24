module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Accounts
public import Mettapedia.GSLT.Coordination.InteractionLaws.EachConditionAlone
public import Mettapedia.GSLT.Coordination.InteractionLaws.TakenOnce
public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses
public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence
public import Mettapedia.GSLT.Coordination.InteractionLaws.Order
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRulesControls
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingInLine
public import Mettapedia.GSLT.Coordination.InteractionLaws.FiringAgain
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
* `Absence`: rules that go only if something isn't there: what comes instead, and two that exclude each other.
* `Order`: what is passed over isn't in the way and keeps its place; first come, first served.
* `FiringAgain`: when a rule that takes nothing fires again.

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
| a receiver goes on past messages that it doesn't want | `Interaction.Answers.passes_over` | `Answers` |
| and those keep their places | `Interaction.passed_over_in_place` | `KeepsPlaces`, `Leaves` |
| first come, first served | `Interaction.InOrder.run`, `Interaction.InOrder.oldest` | `InOrder` |
| what comes instead comes at once, and only if nothing is there now | `Interaction.Answers.decides`, `Interaction.AsksNow.default_only_if_none` | `Answers`; `AsksNow`, `Finds` |
| of two that make a mark and exclude the mark of the other never both go; exactly one goes | `Interaction.AsksNow.never_both`, `Interaction.exactly_one_goes` | `AsksNow`, `Leaves`; and `Answers`, `Spends` |
| a rule that takes nothing fires again with what has ended and holds again | `FiringAgain.fires_again` | `Prompt` |
| and not with what was there at every look since | `FiringAgain.not_again`, `FiringAgain.unseen` | `Sparing` |

## The systems

Each uses the step relation of its own model, and says which conditions it meets.

| system | module | steps | conditions on what steps do | on what can happen |
|---|---|---|---|---|
| `await`, `whenever`, `choose` in a store | `WaitingRules`, with programs in `WaitingRulesControls` | `Equivalence.Agents.Fires` | all | `Open` |
| the same, with atoms and rules in a line | `WaitingInLine` | those of `Equivalence.Agents.Fires` that the line prefers | all | `Answers` |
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
  `ErlangReceive.not_open`). This is the condition `Open`. Where it holds, no order of the messages is the order in which
  they are received (`Interaction.Open.no_order`), and a bag has no places (`Interaction.no_places_in_a_bag`). A space that
  is kept and searched in a line serves in order, as Erlang's mailbox does (`WaitingInLine.takes_in_order`,
  `ErlangReceive.serving_inOrder`).
* A default, something that comes instead if nothing is there now, needs a rule that asks for an absence. What a rule
  without one can do it can do beside whatever else is there (`Interaction.Open.goes_beside_more`), so the rho calculus and
  Rholang's receives have none (`RhoCommunication.goes_beside_more`, `RholangReceives.goes_beside_more`). Erlang has it
  as the limit zero (`ErlangReceive.gives_up_only_where_none`, `ErlangReceive.decides_at_once`), a store of waiting rules
  as `else` (`WaitingRules.else_only_if_none`, `WaitingRules.else_at_once`), and CHR by the order of its rules
  (`ConstraintHandlingRules.Controls.default_by_order`).
* A rule that takes nothing must remember for what it fired. With a propagation history it never fires twice with the same
  constraints, also if the absence that it asks for has ended and holds again (`FiringAgain.history_sparing`,
  `FiringAgain.standing_rule_refuses`). A `whenever` remembers only what its last look found, so then it fires again
  (`FiringAgain.whenever_fires_again`). The two agree exactly if no choice that has ended ever holds again
  (`FiringAgain.history_prompt_iff`).

Everything here is about models of the languages. That a system's code keeps to its model is another question.
-/

@[expose] public section
