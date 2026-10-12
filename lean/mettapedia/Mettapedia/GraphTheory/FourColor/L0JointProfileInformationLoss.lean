import Mettapedia.GraphTheory.FourColor.KempeBoundaryObservation
import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

/-! # Information loss in a six-port physical Kempe interface

Two proper fields on one cubic incidence exterior have the same six port
colours and the same port connectivity for all three Tait colour pairs.
The physical component switch at port zero for colours zero and two gives
different next connectivity, and a second rooted switch gives different
port colours. Saturated chains certify the literal components.

Both initial words extend through the L0 four-vertex path. The obstruction
concerns an exact deterministic update of this observer; it refutes neither
the L0 repair contract nor the existence of successful colouring choices.
Planarity and fullerene occurrence supply are not asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.L0JointProfileInformationLoss

open SimpleGraph KempeBoundaryObservation
open Mettapedia.GSLT.Core.NonFactorization
open GoertzelV24ForkInterfaceSupport IncidenceKempeSwitch

set_option maxRecDepth 10000

abbrev Vertex := Fin 50
abbrev Edge := Fin 78

def inc : Edge → Finset Vertex :=
  ![{0,3},{0,8},{0,18},{1,15},{1,16},{1,27},{2,5},{2,7},{2,48},{3,4},{3,44},{4,19},{4,33},{5,22},{5,23},{6,31},{6,43},{6,45},{7,37},{7,49},{8,9},{8,37},{9,20},{10,11},{10,23},{10,33},{11,22},{11,36},{12,13},{12,21},{12,34},{13,14},{13,29},{14,17},{14,24},{15,16},{15,36},{16,26},{17,25},{17,30},{18,19},{18,26},{19,27},{20,21},{20,32},{21,28},{22,23},{24,25},{25,39},{26,27},{28,46},{28,47},{29,30},{29,48},{30,49},{31,32},{31,34},{32,45},{33,42},{34,42},{35,38},{35,40},{36,37},{38,41},{39,40},{39,41},{40,41},{42,43},{43,44},{44,45},{46,47},{48,49},{9},{35},{38},{24},{46},{47}]

def port : Fin 6 → Edge := ![72,73,74,75,76,77]

def values : Fin 4 → Edge → Fin 3 :=
  ![![0,1,2,2,0,1,0,1,2,2,1,1,0,2,1,0,2,1,0,2,0,2,1,0,2,1,1,2,0,2,1,1,2,0,2,1,0,2,1,2,0,1,2,0,2,1,0,0,2,0,0,2,0,1,1,1,2,0,2,0,2,0,1,1,1,0,2,1,0,2,1,0,2,1,0,1,2,0],![0,1,2,2,1,0,1,2,0,2,1,0,1,2,0,1,0,2,1,0,0,2,1,1,2,0,0,2,0,2,1,1,2,0,2,0,1,2,1,2,1,0,2,0,2,1,1,0,2,1,0,2,0,1,1,0,2,1,2,0,2,0,0,1,1,0,2,1,2,0,1,2,2,1,0,1,2,0],![2,1,0,0,2,1,2,1,0,0,1,1,2,0,1,2,0,1,2,0,2,0,1,2,0,1,1,0,2,0,1,1,0,2,0,1,2,0,1,0,2,1,0,2,0,1,2,2,0,2,0,2,2,1,1,1,0,2,0,2,0,2,1,1,1,2,0,1,2,0,1,2,0,1,2,1,2,0],![0,1,2,2,1,0,1,2,0,2,1,0,1,0,2,1,0,2,1,0,2,0,1,1,0,2,2,0,2,0,1,1,0,2,0,0,1,2,1,0,1,0,2,2,0,1,1,2,0,1,0,2,2,1,1,2,0,1,0,2,0,2,2,1,1,2,0,1,2,0,1,2,0,1,2,1,2,0]]

def pair : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

private def channel : Fin 4 → Fin 3 → Fin 2 → List Edge :=
  ![![![[73,61,64,65,63,74],[75,47,38,33,31,28,30,59,67,68,10,0,1,20,22,43,45,50,70,77]],![[72,20,21,18,19,71,8,6,13,46,24,23,27,36,3,4,37,49,42,40,2,0,9,12,58,59,56,15,16,68,69,57,44,43,29,28,32,52,39,33,34,47,48,65,66,61,60,74],[76,50,51,77]],![[72,22,44,55,56,30,29,45,51,70,76],[73,60,63,66,64,48,38,39,54,19,7,8,53,32,31,34,75]]],![![[73,61,64,65,63,74],[75,47,38,33,31,28,30,59,67,16,15,55,57,69,10,0,1,20,22,43,45,50,70,77]],![[72,20,21,62,27,26,13,14,24,25,58,59,56,55,44,43,29,28,32,52,39,33,34,47,48,65,66,61,60,74],[76,50,51,77]],![[72,22,44,57,17,15,56,30,29,45,51,70,76],[73,60,63,66,64,48,38,39,54,71,53,32,31,34,75]]],![![[72,22,44,55,56,30,29,45,50,70,77],[73,60,63,66,64,48,38,39,54,19,7,8,53,32,31,34,75]],![[72,20,21,18,19,71,8,6,13,46,24,23,27,36,3,4,37,49,42,40,2,0,9,12,58,59,56,15,16,68,69,57,44,43,29,28,32,52,39,33,34,47,48,65,66,61,60,74],[76,50,51,77]],![[73,61,64,65,63,74],[75,47,38,33,31,28,30,59,67,68,10,0,1,20,22,43,45,51,70,76]]],![![[72,22,44,57,69,10,0,1,21,18,19,54,39,38,48,64,66,63,60,73],[75,34,31,32,53,8,6,13,46,24,23,27,36,35,4,5,49,41,40,11,12,58,67,16,15,56,30,29,45,50,70,77]],![[72,20,21,62,27,26,13,14,24,25,58,59,56,55,44,43,29,28,32,52,39,33,34,47,48,65,66,61,60,74],[76,50,51,77]],![[73,61,64,65,63,74],[75,47,38,33,31,28,30,59,67,68,10,9,12,25,23,26,46,14,6,7,18,62,36,3,4,37,49,42,40,2,1,20,22,43,45,51,70,76]]]]

theorem cubic_incidence :
    (∀ v : Vertex, (Finset.univ.filter fun e => v ∈ inc e).card = 3) ∧
    (∀ p : Fin 6, (inc (port p)).card = 1) ∧
    (∀ e : Edge, e.val < 72 → (inc e).card = 2) := by decide +kernel

abbrev exterior := graph inc Finset.univ

instance : DecidableRel exterior.Adj := by
  unfold exterior graph
  infer_instance

theorem proper : ∀ s, Proper inc Finset.univ (values s) := by decide +kernel

def state (s : Fin 4) : exterior.Coloring (Fin 3) :=
  colouring inc Finset.univ (values s) (proper s)

set_option synthInstance.maxSize 1024 in
private theorem channel_certificate : ∀ f j k,
    (channel f j k).IsChain exterior.Adj ∧
    (∀ e ∈ channel f j k, values f e = (pair j).1 ∨ values f e = (pair j).2) ∧
    (∀ e ∈ channel f j k, ∀ z, exterior.Adj e z →
      (values f z = (pair j).1 ∨ values f z = (pair j).2) → z ∈ channel f j k) := by
  decide +kernel

private theorem channel_coverage : ∀ f j p,
    (values f (port p) = (pair j).1 ∨ values f (port p) = (pair j).2) →
    ∃ k, port p ∈ channel f j k := by decide +kernel

private def code (f : Fin 4) (j : Fin 3) (p q : Fin 6) : Prop :=
  ∃ k : Fin 2, port p ∈ channel f j k ∧ port q ∈ channel f j k

private instance (f : Fin 4) (j : Fin 3) (p q : Fin 6) :
    Decidable (code f j p q) := by
  unfold code
  infer_instance

private theorem connected_iff_code (f : Fin 4) (j : Fin 3) (p q : Fin 6) :
    PairConnected (state f) (pair j).1 (pair j).2 (port p) (port q) ↔ code f j p q := by
  constructor
  · rintro ⟨hp, hq, path⟩
    obtain ⟨k, hpk⟩ := channel_coverage f j p hp
    obtain ⟨hc, ha, hs⟩ := channel_certificate f j k
    let K := ((state f).bicoloredSubgraph (pair j).1 (pair j).2).connectedComponentMk
      ⟨port p, hp⟩
    have hqK : port q ∈ (state f).kempeComponentSet (pair j).1 (pair j).2 K :=
      ⟨hq, (ConnectedComponent.sound path).symm⟩
    refine ⟨k, hpk, ?_⟩
    exact ((state f).kempe_component_iff_mem_chain (pair j).1 (pair j).2 K
      (channel f j k) hc ha hs hpk ((state f).mem_kempeComponentSet_self hp)
      (port q)).mp hqK
  · rintro ⟨k, hpk, hqk⟩
    obtain ⟨hc, ha, hs⟩ := channel_certificate f j k
    have hp : port p ∈ (state f).bicoloredSet (pair j).1 (pair j).2 := ha _ hpk
    have hq : port q ∈ (state f).bicoloredSet (pair j).1 (pair j).2 := ha _ hqk
    let K := ((state f).bicoloredSubgraph (pair j).1 (pair j).2).connectedComponentMk
      ⟨port p, hp⟩
    have hqK := ((state f).kempe_component_iff_mem_chain (pair j).1 (pair j).2 K
      (channel f j k) hc ha hs hpk ((state f).mem_kempeComponentSet_self hp)
      (port q)).mpr hqk
    exact ⟨hp, hq, ConnectedComponent.exact hqK.choose_spec.symm⟩

/-- The actual boundary word and the three complete physical port partitions. -/
abbrev Observation := (Fin 6 → Fin 3) × (Fin 3 → Fin 6 → Fin 6 → Prop)

def observe (C : exterior.Coloring (Fin 3)) : Observation :=
  (C ∘ port, fun j p q => PairConnected C (pair j).1 (pair j).2 (port p) (port q))

private theorem initial_word : ∀ p, values 0 (port p) = values 1 (port p) := by
  decide +kernel

private theorem initial_code : ∀ j p q, code 0 j p q ↔ code 1 j p q := by
  decide +kernel

/-- All six colours and all current pair partitions agree. -/
theorem same_observation : observe (state 0) = observe (state 1) := by
  apply Prod.ext
  · exact funext initial_word
  · funext j p q
    exact propext ((connected_iff_code 0 j p q).trans
      ((initial_code j p q).trans (connected_iff_code 1 j p q).symm))

private def before : Fin 2 → Fin 4 := ![0,1]
private def after : Fin 2 → Fin 4 := ![2,3]

private theorem root_active : ∀ f, values (before f) (port 0) = 0 ∨
    values (before f) (port 0) = 2 := by decide +kernel

private theorem root_channel : ∀ f, port 0 ∈ channel (before f) 1 0 := by
  decide +kernel

private theorem switch_certificate : ∀ f e,
    values (after f) e = if e ∈ channel (before f) 1 0 then
      Equiv.swap (0 : Fin 3) 2 (values (before f) e) else values (before f) e := by
  decide +kernel

/-- Each displayed successor is the physical component switch rooted at the
same actual port, rather than an independently chosen boundary change. -/
theorem literal_switch (f : Fin 2) :
    rootedSwitch (state (before f)) 0 2 (port 0) = state (after f) := by
  have hp : port 0 ∈ (state (before f)).bicoloredSet 0 2 := root_active f
  rw [rootedSwitch, dite_eq_left hp]
  apply DFunLike.ext
  intro e
  obtain ⟨hc, ha, hs⟩ := channel_certificate (before f) 1 0
  rw [(state (before f)).swap_apply_of_chain 0 2 _
    (channel (before f) 1 0) hc ha hs (root_channel f)
    ((state (before f)).mem_kempeComponentSet_self hp) e]
  exact (switch_certificate f e).symm

theorem after_connected : PairConnected (state 2) 0 1 (port 0) (port 5) :=
  (connected_iff_code 2 0 0 5).mpr (by decide +kernel)

theorem after_disconnected : ¬ PairConnected (state 3) 0 1 (port 0) (port 5) := by
  change ¬ PairConnected (state 3) (pair 0).1 (pair 0).2 (port 0) (port 5)
  rw [connected_iff_code 3 0 0 5]
  decide +kernel

/-- The same observed input and command have different observed successors. -/
theorem different_after : observe (state 2) ≠ observe (state 3) := by
  intro eq
  have query := congrArg (fun o : Observation => o.2 0 0 5) eq
  exact after_disconnected (Eq.mp query after_connected)

/-- The current complete three-pair profile has no exact deterministic update
for this fixed boundary-rooted physical switch. -/
theorem no_deterministic_update :
    ¬ Factors observe (fun C => observe (rootedSwitch C 0 2 (port 0))) := by
  apply NonTrivialFiber.not_factors
  refine ⟨state 0, state 1, same_observation, ?_⟩
  have first : rootedSwitch (state 0) 0 2 (port 0) = state 2 := literal_switch 0
  have second : rootedSwitch (state 1) 0 2 (port 0) = state 3 := literal_switch 1
  simpa only [first, second] using different_after

/-- The lost distinction changes a port colour after two fixed physical
commands, not just an auxiliary connectivity query. -/
theorem no_two_step_word_update :
    ¬ Factors observe (fun C => fun p : Fin 6 =>
      rootedSwitch (rootedSwitch C 0 2 (port 0)) 0 1 (port 0) (port p)) := by
  classical
  apply NonTrivialFiber.not_factors
  refine ⟨state 0, state 1, same_observation, ?_⟩
  intro eq
  have at_port := congrFun eq 5
  have first : rootedSwitch (state 0) 0 2 (port 0) = state 2 := literal_switch 0
  have second : rootedSwitch (state 1) 0 2 (port 0) = state 3 := literal_switch 1
  rw [first, second, rootedSwitch_apply, rootedSwitch_apply] at at_port
  simp only [after_connected, after_disconnected, ite_true, ite_false] at at_port
  change Equiv.swap (0 : Fin 3) 1 0 = (0 : Fin 3) at at_port
  simp at at_port

private def taitColor : Fin 3 → Color := ![red,blue,purple]

private def oldEdges : Fin 3 → Color :=
  ![taitColor 1,taitColor 0,taitColor 2]

/-- Both indistinguishable boundary words extend through the smaller L0 path. -/
theorem old_path_extension : ∀ f : Fin 2,
    FullereneL0ColourContract.OldExtension
      (fun p => taitColor (values (before f) (port p))) oldEdges := by decide +kernel

end Mettapedia.GraphTheory.FourColor.L0JointProfileInformationLoss
