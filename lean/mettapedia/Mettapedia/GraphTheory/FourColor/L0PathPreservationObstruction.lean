import Mettapedia.GraphTheory.FourColor.L0PathKempeLift
import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.Kempe.Chain

/-! # A native L0 input requires leaving the smaller-path domain

One literal dodecahedral exterior has a six-palette invariant under every
proper partial transposition whose endpoint still admits the smaller path.
Consequently arbitrarily long histories satisfying that restriction never
reach the checked finishing domain. A genuine single-component switch
leaves the path domain and reconstructs the literal larger rim.

The finite data comprise one field and six active paths, not a colouring
census. Native endpoint rotations and ordered attachment are independently
replayed; this module certifies the actual incidence and colouring claims.
-/

namespace Mettapedia.GraphTheory.FourColor.L0PathPreservationObstruction

open IncidenceKempeSwitch GoertzelV24ForkInterfaceSupport
open FullereneL0ColourContract L0PathKempeLift L0RimCoclosure L0CanonicalObstruction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

abbrev Edge := Fin 27
abbrev Vertex := Fin 20

def inc : Edge → Finset Vertex := ![{3, 4}, {3, 19}, {4, 5}, {4, 17}, {5, 15}, {7, 8}, {7, 14}, {8, 9}, {9, 10}, {9, 13}, {10, 11}, {11, 12}, {11, 18}, {12, 13}, {12, 16}, {13, 14}, {14, 15}, {15, 16}, {16, 17}, {17, 18}, {18, 19}, {19}, {3}, {5}, {7}, {8}, {10}]
abbrev exterior := IncidenceKempeSwitch.graph inc Finset.univ
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

def initialAssignment : Edge → Fin 3 := ![2, 1, 1, 0, 2, 0, 2, 1, 0, 2, 2, 0, 1, 1, 2, 0, 1, 0, 1, 2, 0, 2, 0, 0, 1, 2, 1]

def palette : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

def assignment (p : Fin 6) (e : Edge) : Fin 3 := palette p (initialAssignment e)

theorem assignment_proper (p : Fin 6) : Proper inc Finset.univ (assignment p) := by
  revert p
  decide +kernel

abbrev Field := exterior.Coloring (Fin 3)
def field (p : Fin 6) : Field := colouring inc Finset.univ (assignment p) (assignment_proper p)
abbrev initial := field 0

def port (p : Fin 6) : Edge := ⟨21+p.val,by omega⟩
def taitWord (a : Edge → Fin 3) : Word := fun p => ![red,blue,purple] (a (port p))

def Admits (C : Field) : Prop := AdmitsPath (taitWord C)
  deriving Decidable

def Trapped (C : Field) : Prop := ∃ p, C = field p

theorem initial_admits : Admits initial := by decide +kernel

def channels : Fin 3 → Fin 2 → List Edge := ![![[22, 1, 20, 12, 11, 13, 15, 16, 17, 18, 3, 2, 23], [24, 5, 7, 8, 26]], ![[21, 20, 19, 3, 0, 22], [23, 4, 17, 14, 11, 10, 8, 9, 15, 6, 5, 25]], ![[21, 1, 0, 2, 4, 16, 6, 24], [25, 7, 9, 13, 14, 18, 19, 12, 10, 26]]]

private def pairIndex (p : Fin 6) (r s : Fin 3) : Fin 3 :=
  if (palette p 0 = r ∨ palette p 0 = s) ∧
      (palette p 1 = r ∨ palette p 1 = s) then 0
  else if (palette p 0 = r ∨ palette p 0 = s) ∧
      (palette p 2 = r ∨ palette p 2 = s) then 1 else 2

private def channel (p : Fin 6) (r s : Fin 3) (i : Fin 2) : List Edge :=
  channels (pairIndex p r s) i

private theorem channel_data : ∀ p r s i, r ≠ s →
    (channel p r s i).IsChain exterior.Adj ∧
    (∀ e ∈ channel p r s i, assignment p e = r ∨ assignment p e = s) ∧
    (channel p r s i).head! ∈ channel p r s i := by
  decide +kernel

private theorem channel_cover : ∀ p r s e, r ≠ s →
    (assignment p e = r ∨ assignment p e = s) →
      ∃ i, e ∈ channel p r s i := by decide +kernel

private theorem changed_on_chain (C D : Field) (r s : Fin 3)
    (changeHyp : ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e))
    (chain : List Edge) (connected : chain.IsChain exterior.Adj)
    (active : ∀ e ∈ chain, C e = r ∨ C e = s)
    {u v : Edge} (hu : u ∈ chain) (hv : v ∈ chain) :
    (D u ≠ C u ↔ D v ≠ C v) := by
  have carries : chain.IsChain (fun u v => D u ≠ C u ↔ D v ≠ C v) :=
    connected.imp_of_mem_imp fun u v hu hv adj =>
      ⟨fun changed => C.changed_neighbour_of_pointwise_swap D r s changeHyp changed adj (active v hv),
       fun changed => C.changed_neighbour_of_pointwise_swap D r s changeHyp changed adj.symm (active u hu)⟩
  cases chain with
  | nil => simp at hu
  | cons root rest =>
    have fromRoot (e : Edge) (he : e ∈ root :: rest) : D root ≠ C root ↔ D e ≠ C e := by
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact carries.rel_cons he
    exact (fromRoot u hu).symm.trans (fromRoot v hv)

private def model (p : Fin 6) (r s : Fin 3) (bits : Fin 2 → Bool) (e : Edge) : Fin 3 :=
  if ∃ i, bits i = true ∧ e ∈ channel p r s i then Equiv.swap r s (assignment p e)
  else assignment p e

/-- Only two component choices are tested, for one base field and its six
palettes. The path test uses its unique forced witness. -/
private theorem model_closed : ∀ p r s (bits : Fin 2 → Bool), r ≠ s →
    AdmitsPath (taitWord (model p r s bits)) →
      ∃ q, ∀ e, model p r s bits e = assignment q e := by
  decide +kernel

/-- Properness makes a partial transposition constant along each actual
active path. This exhausts arbitrary unions and arbitrarily long phases. -/
theorem trapped_partial (C D : Field) (p : Fin 6) (same : C = field p)
    (r s : Fin 3) (changeHyp : ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e))
    (admits : Admits D) : Trapped D := by
  subst C
  by_cases equal : r = s
  · subst s
    refine ⟨p,?_⟩
    apply DFunLike.ext
    intro e
    simpa using changeHyp e
  let bits : Fin 2 → Bool := fun i => decide (D (channel p r s i).head! ≠ assignment p (channel p r s i).head!)
  have observed : ∀ e, D e = model p r s bits e := by
    intro e
    by_cases active : assignment p e = r ∨ assignment p e = s
    · obtain ⟨i,inside⟩ := channel_cover p r s e equal active
      have uniform (j : Fin 2) (he : e ∈ channel p r s j) :
          bits j = true ↔ D e ≠ assignment p e := by
        obtain ⟨chain,act,root⟩ := channel_data p r s j equal
        change decide (_ ≠ _) = true ↔ _
        rw [decide_eq_true_eq]
        exact changed_on_chain (field p) D r s changeHyp _ chain act root he
      by_cases changed : D e ≠ assignment p e
      · have chosen : ∃ j, bits j = true ∧ e ∈ channel p r s j :=
          ⟨i,(uniform i inside).mpr changed,inside⟩
        rw [model,ite_eq_left chosen]
        exact (changeHyp e).resolve_left changed
      · have noChosen : ¬ ∃ j, bits j = true ∧ e ∈ channel p r s j := by
          rintro ⟨j,hj,he⟩
          exact changed ((uniform j he).mp hj)
        rw [model,ite_eq_right noChosen]
        exact not_not.mp changed
    · have noChosen : ¬ ∃ i, bits i = true ∧ e ∈ channel p r s i := by
        rintro ⟨i,_,he⟩
        exact active ((channel_data p r s i equal).2.1 e he)
      rw [model,ite_eq_right noChosen]
      rcases changeHyp e with same | swapped
      · exact same
      · exact swapped.trans (Equiv.swap_apply_of_ne_of_ne
          (fun h => active (.inl h)) (fun h => active (.inr h)))
  have shape : AdmitsPath (taitWord (model p r s bits)) := by
    change AdmitsPath (taitWord (fun e => D e)) at admits
    simpa only [funext observed] using admits
  obtain ⟨q,read⟩ := model_closed p r s bits equal shape
  exact ⟨q,DFunLike.ext _ _ fun e => (observed e).trans (read e)⟩

/-- An overapproximation of physical component-union changes. Both fields
are complete proper colourings; only the endpoint path-domain guard is added. -/
def PreservingStep (C D : Field) : Prop :=
  Admits D ∧ ∃ r s, ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e)

/-- No history length bound or preferred colour-pair schedule is imposed. -/
theorem preserving_history_trapped {last : Field}
    (history : Relation.ReflTransGen PreservingStep initial last) : Trapped last := by
  induction history with
  | refl => exact ⟨0,rfl⟩
  | @tail current last previous step ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨admitted,r,s,changeHyp⟩ := step
    exact trapped_partial current last p hp r s changeHyp admitted

private theorem palette_not_finishing : ∀ p : Fin 6, ¬ FinishingTest (taitWord (assignment p)) := by
  decide +kernel

/-- Every smaller-path-preserving history misses the checked finishing
relation, including arbitrary proper partial-transposition phases. -/
theorem preserving_history_not_ready {last : Field}
    (history : Relation.ReflTransGen PreservingStep initial last) : ¬ Ready (taitWord last) := by
  obtain ⟨p,rfl⟩ := preserving_history_trapped history
  exact fun h => palette_not_finishing p ((finishingTest_iff _).mpr h)

/-- Every ordinary current-component switch with an admitted endpoint is
covered by the stronger relation used in the obstruction. -/
theorem component_step_preserving (C : Field) (r s : Fin 3)
    (K : (C.bicoloredSubgraph r s).ConnectedComponent)
    (admits : Admits (C.swapOnKempeComponent r s K)) :
    PreservingStep C (C.swapOnKempeComponent r s K) := by
  refine ⟨admits,r,s,fun e => ?_⟩
  by_cases member : e ∈ C.kempeComponentSet r s K
  · exact .inr (C.swapOnKempeComponent_apply_of_mem member)
  · exact .inl (C.swapOnKempeComponent_apply_of_not_mem member)

private theorem history_preserving_or_exits {last : Field}
    (history : Relation.ReflTransGen exterior.KempeStep initial last) :
    Relation.ReflTransGen PreservingStep initial last ∨
      ∃ middle : Field, Relation.ReflTransGen exterior.KempeStep initial middle ∧
        Relation.ReflTransGen exterior.KempeStep middle last ∧ ¬ Admits middle := by
  induction history with
  | refl => exact .inl .refl
  | @tail current last previous step ih =>
    by_cases admitted : Admits last
    · rcases ih with preserved | ⟨middle,firstPart,lastPart,failed⟩
      · obtain ⟨r,s,K,rfl⟩ := step
        exact .inl (preserved.tail (component_step_preserving current r s K admitted))
      · exact .inr ⟨middle,firstPart,lastPart.tail step,failed⟩
    · exact .inr ⟨last,previous.tail step,.refl,admitted⟩

/-- Every successful actual history reaches a field outside the smaller
relation, possibly its finishing field. All three pairs and all current
components are permitted, with no bound on history length. -/
theorem ready_history_must_leave_path {last : Field}
    (history : Relation.ReflTransGen exterior.KempeStep initial last)
    (ready : Ready (taitWord last)) :
    ∃ middle : Field, Relation.ReflTransGen exterior.KempeStep initial middle ∧
      Relation.ReflTransGen exterior.KempeStep middle last ∧ ¬ Admits middle := by
  rcases history_preserving_or_exits history with preserved | exited
  · exact (preserving_history_not_ready preserved ready).elim
  · exact exited

/-- The escaped field has no compatible smaller-path witness at all,
rather than merely failing one chosen interior palette. -/
theorem ready_history_has_no_path_witness {last : Field}
    (history : Relation.ReflTransGen exterior.KempeStep initial last)
    (ready : Ready (taitWord last)) :
    ∃ middle : Field, Relation.ReflTransGen exterior.KempeStep initial middle ∧
      Relation.ReflTransGen exterior.KempeStep middle last ∧
      ∀ x, ¬ OldExtension (taitWord middle) x := by
  obtain ⟨middle,firstPart,lastPart,failed⟩ := ready_history_must_leave_path history ready
  exact ⟨middle,firstPart,lastPart,fun x hx => failed ((admitsPath_iff _).mpr ⟨x,hx⟩)⟩

def repairComponent : (initial.bicoloredSubgraph 0 2).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 2).connectedComponentMk ⟨21,Or.inr rfl⟩

def repaired : Field := initial.swapOnKempeComponent 0 2 repairComponent

def repairAssignment (e : Edge) : Fin 3 :=
  if e ∈ channel 0 0 2 0 then Equiv.swap 0 2 (assignment 0 e) else assignment 0 e

/-- The displayed six-edge path is the whole current component. -/
theorem repair_component_members (e : Edge) :
    e ∈ initial.kempeComponentSet 0 2 repairComponent ↔ e ∈ channel 0 0 2 0 := by
  have facts := channel_data 0 0 2 0 (by decide)
  have closed : ∀ e ∈ channel 0 0 2 0, ∀ f, exterior.Adj e f →
      (assignment 0 f = 0 ∨ assignment 0 f = 2) → f ∈ channel 0 0 2 0 := by
    decide +kernel
  exact initial.kempe_component_iff_mem_chain 0 2 repairComponent _ facts.1 facts.2.1 closed
    (by decide +kernel : (21 : Edge) ∈ channel 0 0 2 0)
    (initial.mem_kempeComponentSet_self (Or.inr rfl)) e

theorem repair_read (e : Edge) : repaired e = repairAssignment e := by
  by_cases member : e ∈ channel 0 0 2 0
  · rw [repairAssignment,ite_eq_left member]
    exact initial.swapOnKempeComponent_apply_of_mem ((repair_component_members e).mpr member)
  · rw [repairAssignment,ite_eq_right member]
    exact initial.swapOnKempeComponent_apply_of_not_mem
      (fun h => member ((repair_component_members e).mp h))

def rim : Fin 9 → Color := ![blue,red,blue,purple,red,blue,red,purple,purple]

theorem repair_leaves_path : ¬ Admits repaired := by
  change ¬ AdmitsPath (taitWord (fun e => repaired e))
  rw [funext repair_read]
  decide +kernel

theorem repair_rim : NewExtension (taitWord repaired) rim := by
  change NewExtension (taitWord (fun e => repaired e)) rim
  rw [funext repair_read]
  decide +kernel

/-- This obstruction is not a trapped unrestricted class: one actual
component switch supplies the larger rim and leaves the smaller domain. -/
theorem actual_repair : exterior.KempeStep initial repaired ∧
    ¬ Admits repaired ∧ NewExtension (taitWord repaired) rim :=
  ⟨⟨0,2,repairComponent,rfl⟩,repair_leaves_path,repair_rim⟩

end
end Mettapedia.GraphTheory.FourColor.L0PathPreservationObstruction
