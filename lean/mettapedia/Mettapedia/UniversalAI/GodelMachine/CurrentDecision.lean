module

public import Mettapedia.UniversalAI.GodelMachine.Basic

/-!
# Comparing a policy change at the current decision

A common first action reveals a bit. The rare observation calls for
left, the common observation for right. A correct second action earns
one. The environment, utility, horizon, discount, interpreter and
semantic proof system are fixed throughout.

* From the start, always going right at the second step scores 3/4,
  against 1/4 for always going left. The global switch accepts the edit.
* At a reachable history where the rare bit is known, the very same
  switch changes the remaining value from one to zero.
* A Boolean guard checks the comparison at either decision. A single
  policy using that bit scores one without changing policy names.
* A successor choosing left or right from a message alone can achieve
  this guarantee exactly when the message distinguishes the two cues.

The starting-value theorem in Basic continues to hold. The comparison
here is for a different use of that score, after evidence arrives.
`FormalSystem` in Basic is a semantic interface on propositions.
`provable_iff_holds` explains why its provability predicate alone cannot
measure proof-search effort. Proof codes and derivations are separate
objects in GodelMachine.ProofSystem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.UniversalAI.GodelMachine.CurrentDecision

open BayesianAgents SelfModification
open scoped ENNReal

/-- Propositional extensionality makes any true proposition equal to
True. Transporting `provable_true` along that equality gives provability.
This supplies no algorithm for deciding a proposition. -/
theorem provable_iff_holds (F : FormalSystem) (φ : Prop) :
    F.provable φ ↔ φ := by
  refine ⟨F.sound φ, fun h => ?_⟩
  rw [propext (iff_true_intro h)]
  exact F.provable_true

theorem valid_iff_score (before after : GodelMachineState) :
    validModification before after ↔
      expectedUtilityFromStart after > expectedUtilityFromStart before :=
  provable_iff_holds _ _

/-- The example is inhabited. The comparisons below work for every
formal system supplied by the semantic interface. -/
theorem system_exists : Nonempty FormalSystem := by
  exact ⟨{ axioms := ∅
           provable := fun φ => φ
           sound := fun _ h => h
           axioms_provable := by simp
           modus_ponens := fun _ _ h f => f h
           provable_true := trivial }⟩

/-- The first observation carries all decision-relevant information.
The second observation is ignored by the utility. -/
noncomputable def environment : EnvProb := fun _ e =>
  if e.rewardBit then 0 else if e.obs then 3 / 4 else 1 / 4

theorem normalized (h : History) : ∑ e : Percept, environment h e = 1 := by
  norm_num [environment, Percept.obs, Percept.rewardBit, sum_percepts, List.foldl]
  rw [← one_div, ← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by finiteness)

def observed (cue : Bool) : History := [.act .stay, .per (.mk cue false)]

/-- Policy name zero fixes left, one fixes right, two uses the bit.
Other names default to left. Each policy waits at the first step and
keeps its own policy name at both steps. -/
def pick (name : PolicyName) (cue : Bool) : Action :=
  if name = 2 then (if cue then .right else .left)
  else if name = 1 then .right else .left

def run : PolicyInterpreter := fun name h =>
  match h with
  | [.act .stay, .per cue] => ⟨pick name cue.obs, name⟩
  | _ => ⟨.stay, name⟩

def score : Utility
  | [.act .stay, .per cue, .act a, .per _] =>
    if a = (if cue.obs then .right else .left) then 1 else 0
  | _ => 0

noncomputable def machine (F : FormalSystem) (name : PolicyName) : GodelMachineState :=
  { policy := run name, utility := score, formalSystem := F, envProb := environment,
    policyInterp := run, γ := ⟨1, by norm_num, le_rfl⟩, horizon := 2 }

/-- Only the policy varies. In particular the comparison holds fixed
the original utility and interpretation of subsequent actions. -/
theorem common_model (F : FormalSystem) (i j : PolicyName) :
    (machine F i).toRealisticValueData = (machine F j).toRealisticValueData ∧
    (machine F i).horizon = (machine F j).horizon := ⟨rfl, rfl⟩

theorem cue_reachable (F : FormalSystem) (name : PolicyName) (cue : Bool) :
    let m := machine F name
    m.policy [] = ⟨.stay, name⟩ ∧
    m.policyInterp name = m.policy ∧ DecisionHistory (observed cue) ∧
    0 < branchWeight m.envProb [] .stay (.mk cue false) := by
  refine ⟨rfl, rfl, ⟨rfl, by simp [observed]⟩, ?_⟩
  cases cue <;> norm_num [branchWeight, machine, environment, Percept.obs, Percept.rewardBit,
    ENNReal.toReal_div]

/-- With one decision left, evaluate both policies in the incumbent's
model at the observed history. -/
noncomputable def remaining (F : FormalSystem) (cue : Bool) (policy : SelfModPolicy) :=
  vValueRealistic (machine F 0).toRealisticValueData policy (observed cue) 1

/-- No policy can gain extra reward by changing its future policy name
at the last decision. Only the current action enters the score. -/
theorem remaining_eq (F : FormalSystem) (cue : Bool) (policy : SelfModPolicy) :
    remaining F cue policy =
      if (policy (observed cue)).worldAction = (if cue then .right else .left)
        then 1 else 0 := by
  cases cue <;>
    norm_num [remaining, observed, machine, GodelMachineState.toRealisticValueData,
      vValueRealistic, qValueRealistic, finiteQ, RealisticValueData.toFinite, branchWeight,
      nextHistory, score, environment, Percept.obs, Percept.rewardBit, History.wellFormed,
      sum_percepts, List.foldl, ENNReal.toReal_div]

theorem after_observation (F : FormalSystem) (cue : Bool) :
    remaining F cue (run 0) = (if cue then 0 else 1) ∧
    remaining F cue (run 1) = (if cue then 1 else 0) ∧
    remaining F cue (run 2) = 1 := by
  cases cue <;> simp [remaining_eq, observed, run, pick, Percept.obs]

theorem starting_values (F : FormalSystem) :
    expectedUtilityFromStart (machine F 0) = 1/4 ∧
    expectedUtilityFromStart (machine F 1) = 3/4 ∧
    expectedUtilityFromStart (machine F 2) = 1 := by
  norm_num [expectedUtilityFromStart, expectedUtility, machine,
    GodelMachineState.toRealisticValueData, vValueRealistic, qValueRealistic,
    finiteQ, RealisticValueData.toFinite, branchWeight, nextHistory,
    run, pick, score, environment, Percept.obs, Percept.rewardBit, History.wellFormed,
    sum_percepts, List.foldl, ENNReal.toReal_div]

/-- This switch improves the score it actually compares. At the rare
observation, adopting its chosen policy loses the entire remaining reward. -/
theorem accepted_reversal (F : FormalSystem) (t : Nat) :
    let old := machine F 0
    let proposed := machine F 1
    let chosen := globalSwitch old [proposed] t
    validModification old proposed ∧ chosen = proposed ∧
      remaining F false old.policy = 1 ∧ remaining F false chosen.policy = 0 := by
  obtain ⟨a, b, _⟩ := starting_values F
  have valid : validModification (machine F 0) (machine F 1) :=
    (valid_iff_score ..).mpr (by rw [a, b]; norm_num)
  have pickNew : globalSwitch (machine F 0) [machine F 1] t = machine F 1 := by
    simp [globalSwitch, valid]
  refine ⟨valid, pickNew, (after_observation F false).1, ?_⟩
  rw [pickNew]
  exact (after_observation F false).2.1

/-- The local comparison has a computable test in this example. -/
theorem local_guard (F : FormalSystem) (cue : Bool) :
    (cue = true ↔ remaining F cue (run 0) < remaining F cue (run 1)) ∧
    remaining F cue (if cue then run 1 else run 0) = 1 := by
  obtain ⟨old, change, _⟩ := after_observation F cue
  cases cue <;> norm_num [old, change]

/-- Either fixed choice between the two proposals loses for some cue. -/
theorem blind_switch_loses (F : FormalSystem) (change : Bool) :
    ∃ cue, remaining F cue (if change then run 1 else run 0) < remaining F cue (run 2) := by
  refine ⟨!change, ?_⟩
  obtain ⟨old, proposed, adaptive⟩ := after_observation F (!change)
  cases change <;> simp_all

/-- The receiving side commits to one action from the message alone.
It cannot look up the cue in the history. -/
def commit (action : Action) : SelfModPolicy := fun _ => ⟨action, 0⟩

theorem commit_iff (F : FormalSystem) (cue : Bool) (action : Action) :
    remaining F cue (commit action) = 1 ↔ action = (if cue then .right else .left) := by
  rw [remaining_eq]
  cases cue <;> cases action <;> simp [commit]

/-- Without another source of information the message must separate
the two possible cues. One bit is enough. -/
theorem handoff_iff {Message : Type*} (F : FormalSystem) (send : Bool → Message) :
    (∃ choose : Message → Action,
      ∀ cue, remaining F cue (commit (choose (send cue))) = 1) ↔ send false ≠ send true := by
  simp_rw [commit_iff]
  constructor
  · rintro ⟨choose, correct⟩ same
    have left := correct false
    rw [same, correct true] at left
    contradiction
  · intro different
    classical
    refine ⟨fun m => if m = send true then .right else .left, ?_⟩
    intro cue
    cases cue <;> simp [different]

/-- A fixed program is another possible handoff. If the receiver still
sees the cue, even a one-element message type suffices. -/
theorem policy_handoff (F : FormalSystem) :
    ∃ read : Unit → SelfModPolicy, ∀ cue, remaining F cue (read ()) = 1 :=
  ⟨fun _ => run 2, fun cue => (after_observation F cue).2.2⟩

end Mettapedia.UniversalAI.GodelMachine.CurrentDecision
