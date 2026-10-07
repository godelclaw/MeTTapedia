import MettapediaFourColor.StripFoldExample
import Mettapedia.GraphTheory.Kempe.ObservedPair

/-!
# Adaptive restoration of two actual fold inputs

Two colourings of the smaller sphere read back to joint partial witnesses.
Connected representatives of every colour pair prove that one proper
partial transposition cannot restore the hole. Three actual switches do
restore it, with every support interpreted in its current colouring.
One middle switch preserves the five hole-neighbour colours while making
a final repair possible. Thus those observations alone do not determine
one-query repair availability. No uniform three-switch bound is asserted.
-/

namespace FourColor.StripFoldRepairExample

open Color SimpleGraph StripFoldExample
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def includeVertex : Fin 38 → Fin 39 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38]

def observed : Finset (Fin 38) := {8,34,32,33,31}

def quotientValues : Fin 2 → Fin 37 → Color

  | 0 => ![c0,c1,c0,c1,c3,c1,c0,c2,c1,c2,c3,c3,c1,c0,c3,c2,c1,c2,c1,c1,c2,c2,c0,c0,c0,c3,c2,c0,c3,c2,c1,c3,c0,c2,c3,c1,c2]

  | 1 => ![c0,c1,c3,c1,c3,c1,c2,c0,c1,c0,c3,c3,c1,c2,c3,c2,c1,c0,c1,c1,c0,c0,c2,c2,c2,c3,c0,c2,c3,c0,c1,c3,c2,c0,c0,c1,c2]

def values : Fin 2 → Fin 4 → Fin 38 → Color

  | 0 => ![![c0,c1,c0,c1,c3,c1,c0,c2,c1,c2,c3,c3,c1,c0,c3,c2,c1,c2,c1,c1,c2,c2,c0,c0,c0,c3,c2,c0,c3,c2,c1,c3,c0,c2,c3,c3,c1,c2],![c2,c1,c2,c1,c3,c1,c2,c0,c1,c2,c3,c3,c1,c2,c3,c0,c1,c2,c1,c1,c0,c0,c2,c0,c2,c3,c0,c0,c3,c0,c1,c3,c2,c0,c3,c3,c1,c0],![c2,c0,c2,c0,c3,c1,c2,c0,c1,c2,c3,c3,c0,c2,c3,c1,c1,c2,c0,c0,c1,c0,c2,c0,c2,c3,c1,c0,c3,c1,c1,c3,c2,c0,c3,c3,c0,c1],![c2,c0,c2,c0,c3,c1,c2,c0,c2,c1,c3,c3,c0,c2,c3,c1,c1,c2,c0,c0,c1,c0,c2,c0,c2,c3,c1,c0,c3,c1,c1,c3,c2,c0,c3,c3,c0,c1]]

  | 1 => ![![c0,c1,c3,c1,c3,c1,c2,c0,c1,c0,c3,c3,c1,c2,c3,c2,c1,c0,c1,c1,c0,c0,c2,c2,c2,c3,c0,c2,c3,c0,c1,c3,c2,c0,c3,c0,c1,c2],![c2,c1,c3,c1,c3,c1,c0,c2,c1,c0,c3,c3,c1,c0,c3,c0,c1,c0,c1,c1,c2,c2,c0,c2,c0,c3,c2,c2,c3,c2,c1,c3,c0,c2,c3,c2,c1,c0],![c2,c1,c3,c1,c0,c1,c0,c2,c1,c3,c0,c3,c1,c0,c0,c0,c1,c3,c1,c1,c2,c2,c3,c2,c3,c3,c2,c2,c0,c2,c1,c3,c3,c2,c0,c2,c1,c3],![c2,c1,c3,c1,c2,c1,c2,c0,c1,c3,c0,c3,c1,c2,c2,c0,c1,c3,c1,c1,c0,c0,c3,c2,c3,c3,c0,c0,c2,c0,c1,c3,c3,c0,c0,c2,c1,c3]]

def switchPair : Fin 2 → Fin 3 → Color × Color

  | 0 => ![(c0,c2),(c0,c1),(c1,c2)]

  | 1 => ![(c0,c2),(c0,c3),(c0,c2)]

def switchChain : Fin 2 → Fin 3 → List (Fin 38)

  | 0 => ![[0,15,2,29,22,26,13,20,24,21,6,7,6,33,32,33,6,21,24,20,13,26,22,29,2,15,0,37,0],[1,15,12,26,19,20,18,20,19,26,12,29,3,29,12,15,1,37,36,37,1],[8,9,8]]

  | 1 => ![[0,15,0,37,35,32,33,6,7,6,21,24,20,13,26,22,29,22,26,13,20,24,21,6,33,32,35,37,0],[4,24,14,22,14,24,28,17,10,9,34,32,34,9,10,37,10,17,28,24,4],[4,33,6,7,6,21,28,20,13,26,13,20,14,29,14,20,28,27,28,21,6,33,4]]

def blockChain : Fin 2 → Fin 2 → Fin 6 → List (Fin 38)

  | 0 => ![![[32,3,24,5,6,30,27,16,23,8],[32,33],[32,34],[8,7,30,21,5,33],[8,31],[33,31]],![[33,5,21,30,7,8],[33,32],[33,31],[8,9,36,32],[8,31],[32,34]]]

  | 1 => ![![[33,5,21,30,7,8],[33,32],[33,31],[8,23,16,27,30,6,5,24,3,32],[8,31],[32,34]],![[32,36,9,8],[32,33],[32,34],[8,7,30,21,5,33],[8,31],[33,31]]]

def blockStart : Fin 2 → Fin 2 → Fin 6 → Fin 38

  | 0 => ![![32,32,32,8,8,33],![33,33,33,8,8,32]]

  | 1 => ![![33,33,33,8,8,32],![32,32,32,8,8,33]]

def blockEnd : Fin 2 → Fin 2 → Fin 6 → Fin 38

  | 0 => ![![8,33,34,33,31,31],![8,32,31,32,31,34]]

  | 1 => ![![8,32,31,32,31,34],![8,33,34,33,31,31]]

def partialMap : SimpleGraph (Fin 38) := Original.comap includeVertex
instance : DecidableRel partialMap.Adj := by
  intro u v
  change Decidable (Original.Adj (includeVertex u) (includeVertex v))
  infer_instance

theorem include_live : ∀ v, includeVertex v ≠ sourceRead 12 := by decide +kernel
theorem quotient_proper : ∀ s u v, reduced.Adj u v →
    quotientValues s u ≠ quotientValues s v := by decide +kernel
def quotientColour (s : Fin 2) : reduced.Coloring Color :=
  .mk (quotientValues s) (fun h => quotient_proper s _ _ h)
theorem proper : ∀ s t u v, partialMap.Adj u v → values s t u ≠ values s t v := by
  decide +kernel
def state (s : Fin 2) (t : Fin 4) : partialMap.Coloring Color :=
  .mk (values s t) (fun h => proper s t _ _ h)

/-- The initial witnesses are literal readbacks of smaller-map colourings. -/
theorem supplied_by_induction : ∀ s v,
    StripFoldExample.readback (quotientColour s) ⟨includeVertex v,include_live v⟩ = state s 0 v := by
  intro s v
  rw [StripFoldExample.readback_apply]
  exact (by decide +kernel : ∀ s v, quotientColour s (fold (includeVertex v)) = state s 0 v) s v

theorem observed_adj : ∀ v, v ∈ observed ↔ Original.Adj 32 (includeVertex v) := by
  decide +kernel
def pair : Fin 6 → Color × Color := ![(c0,c1),(c0,c2),(c0,c3),(c1,c2),(c1,c3),(c2,c3)]
def phase (t : Fin 2) : Fin 4 := t.castLE (by decide)
theorem covers : ∀ s t c, ∃ v ∈ observed, state s (phase t) v = c := by decide +kernel

theorem block_checked : ∀ s t k,
    (blockChain s t k).IsChain partialMap.Adj ∧
    (∀ v ∈ blockChain s t k,
      state s (phase t) v = (pair k).1 ∨ state s (phase t) v = (pair k).2) ∧
    blockStart s t k ∈ observed ∧ blockEnd s t k ∈ observed ∧
    blockStart s t k ∈ blockChain s t k ∧ blockEnd s t k ∈ blockChain s t k ∧
    state s (phase t) (blockStart s t k) = (pair k).1 ∧
    state s (phase t) (blockEnd s t k) = (pair k).2 := by decide +kernel

/-- A uniform connected-chain argument replaces a census of switch choices. -/
theorem phase_blocked (s t : Fin 2) (k : Fin 6) (D : partialMap.Coloring Color)
    (hpartial : ∀ v, D v = state s (phase t) v ∨
      D v = Equiv.swap (pair k).1 (pair k).2 (state s (phase t) v)) :
    ∀ c, ∃ v ∈ observed, D v = c := by
  obtain ⟨connected,active,hs,he,sc,ec,sa,eb⟩ := block_checked s t k
  exact Coloring.palette_remains_observed (state s (phase t)) D (pair k).1 (pair k).2
    (observed : Set (Fin 38)) (covers s t) (blockChain s t k) connected active hpartial
    (blockStart s t k) (blockEnd s t k) hs he sc ec sa eb

theorem pair_cases : ∀ a b : Color, a = b ∨ ∃ k : Fin 6,
    (a = (pair k).1 ∧ b = (pair k).2) ∨ (a = (pair k).2 ∧ b = (pair k).1) := by
  decide +kernel

theorem any_pair_blocked (s t : Fin 2) (a b : Color) (D : partialMap.Coloring Color)
    (hpartial : ∀ v, D v = state s (phase t) v ∨ D v = Equiv.swap a b (state s (phase t) v)) :
    ∀ c, ∃ v ∈ observed, D v = c := by
  rcases pair_cases a b with same | ⟨k,forward | backward⟩
  · intro c
    obtain ⟨v,hv,value⟩ := covers s t c
    refine ⟨v,hv,?_⟩
    rcases hpartial v with fixed | moved
    · exact fixed.trans value
    · simpa only [same,Equiv.swap_self,Equiv.refl_apply,value] using moved
  · obtain ⟨ha,hb⟩ := forward
    apply phase_blocked s t k D
    simpa only [ha,hb] using hpartial
  · obtain ⟨ha,hb⟩ := backward
    have exchange : Equiv.swap a b = Equiv.swap (pair k).1 (pair k).2 := by
      rw [ha,hb,Equiv.swap_comm]
    apply phase_blocked s t k D
    simpa only [exchange] using hpartial

theorem no_one_pair_restoration (s t : Fin 2) (a b : Color) (D : partialMap.Coloring Color)
    (hpartial : ∀ v, D v = state s (phase t) v ∨ D v = Equiv.swap a b (state s (phase t) v)) :
    ¬ ∃ K : Original.Coloring Color, ∀ v, K (includeVertex v) = D v := by
  rintro ⟨K,agree⟩
  obtain ⟨v,hv,same⟩ := any_pair_blocked s t a b D hpartial (K 32)
  exact K.valid ((observed_adj v).mp hv) (same.symm.trans (agree v).symm)

def current : Fin 3 → Fin 4 := ![0,1,2]
def next : Fin 3 → Fin 4 := ![1,2,3]
def switchRoot : Fin 2 → Fin 3 → Fin 38 := ![![0,1,8],![0,4,4]]
theorem switch_checked : ∀ s i,
    switchRoot s i ∈ switchChain s i ∧ (switchChain s i).IsChain partialMap.Adj ∧
    (∀ v ∈ switchChain s i,
      state s (current i) v = (switchPair s i).1 ∨ state s (current i) v = (switchPair s i).2) ∧
    (∀ v ∈ switchChain s i, ∀ w, partialMap.Adj v w →
      (state s (current i) w = (switchPair s i).1 ∨
       state s (current i) w = (switchPair s i).2) → w ∈ switchChain s i) := by decide +kernel

def command (s : Fin 2) (i : Fin 3) : KempeSeparatedChains.Certificate
    (state s (current i)) (switchPair s i).1 (switchPair s i).2 where
  vertices := switchChain s i
  root := switchRoot s i
  root_mem := (switch_checked s i).1
  connected := (switch_checked s i).2.1
  active := (switch_checked s i).2.2.1
  closed := (switch_checked s i).2.2.2

theorem command_eq (s : Fin 2) (i : Fin 3) : (command s i).swap = state s (next i) := by
  ext v
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ s i v,
    (if v ∈ switchChain s i then Equiv.swap (switchPair s i).1 (switchPair s i).2
      (state s (current i) v) else state s (current i) v) = state s (next i) v) s i v

noncomputable def command_step (s : Fin 2) (i : Fin 3) :
    Step (state s (current i)) (state s (next i)) := by
  have physical := (command s i).step
  rw [command_eq s i] at physical
  exact physical

theorem current_values : current 0 = 0 ∧ current 1 = 1 ∧ current 2 = 2 := by decide +kernel
theorem next_values : next 0 = 1 ∧ next 1 = 2 ∧ next 2 = 3 := by decide +kernel

noncomputable def history (s : Fin 2) : History (state s 0) (state s 3) :=
  .cons (show Step (state s 0) (state s 1) from
    by simpa only [current_values.1,next_values.1] using command_step s 0)
    (.cons (show Step (state s 1) (state s 2) from
      by simpa only [current_values.2.1,next_values.2.1] using command_step s 1)
      (.cons (show Step (state s 2) (state s 3) from
        by simpa only [current_values.2.2,next_values.2.2] using command_step s 2) (.refl _)))
theorem history_length (s : Fin 2) : (history s).length = 3 := rfl

def readVertex : Fin 39 → Fin 38 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,32,33,34,35,36,37]
theorem include_read : ∀ v, v ≠ 32 → includeVertex (readVertex v) = v := by decide +kernel
theorem read_include : ∀ v, readVertex (includeVertex v) = v := by decide +kernel

def toAmbient (C : partialMap.Coloring Color) :
    (StripFoldAmbient.Partial Original sourceRead).Coloring Color :=
  .mk (fun v => C (readVertex v.val)) (by
    intro u v edge
    apply C.valid
    change Original.Adj (includeVertex (readVertex u.val)) (includeVertex (readVertex v.val))
    rw [include_read u.val u.property,include_read v.val v.property]
    exact edge)

def spare : Fin 2 → Color := ![c1,c2]
theorem final_free : ∀ s v, v ∈ observed → state s 3 v ≠ spare s := by decide +kernel

theorem free_neighbours (s : Fin 2) (v : {v : Fin 39 // v ≠ sourceRead 12})
    (edge : Original.Adj (sourceRead 12) v.val) : toAmbient (state s 3) v ≠ spare s := by
  apply final_free s (readVertex v.val)
  rw [observed_adj,include_read v.val v.property]
  exact edge

/-- Restoration uses the same generic omitted-vertex reconstruction law. -/
def reconstructed (s : Fin 2) : Original.Coloring Color :=
  StripFoldAmbient.restore Original sourceRead (toAmbient (state s 3)) (spare s) (free_neighbours s)

theorem reconstructed_agree (s : Fin 2) (v : Fin 38) :
    reconstructed s (includeVertex v) = state s 3 v := by
  have agree := StripFoldAmbient.restore_agree Original sourceRead
    (toAmbient (state s 3)) (spare s) (free_neighbours s) ⟨includeVertex v,include_live v⟩
  exact agree.trans (congrArg (state s 3) (read_include v))

/-- A physical preparation invisible at the hole changes its next repair. -/
theorem silent_middle : ∀ v ∈ observed, state 0 1 v = state 0 2 v := by decide +kernel

theorem third_partial : ∀ v, state 0 3 v = state 0 2 v ∨
    state 0 3 v = Equiv.swap c1 c2 (state 0 2 v) := by decide +kernel

theorem same_observation_different_repair :
    (∀ v ∈ observed, state 0 1 v = state 0 2 v) ∧
    (∀ a b (D : partialMap.Coloring Color),
      (∀ v, D v = state 0 1 v ∨ D v = Equiv.swap a b (state 0 1 v)) →
      ¬ ∃ K : Original.Coloring Color, ∀ v, K (includeVertex v) = D v) ∧
    Nonempty (Step (state 0 2) (state 0 3)) ∧
    (∃ K : Original.Coloring Color, ∀ v, K (includeVertex v) = state 0 3 v) := by
  refine ⟨silent_middle,?_,?_,reconstructed 0,reconstructed_agree 0⟩
  · exact no_one_pair_restoration 0 1
  · exact ⟨by simpa only [current_values.2.2,next_values.2.2] using command_step 0 2⟩

def preparedPhase (t : Fin 2) : Fin 4 := ⟨t.val+1,by omega⟩
theorem prepared_shared : ∀ t,
    StripFoldAmbient.Shared Original sourceRead sourceInjective
      (toAmbient (state 0 (preparedPhase t))) := by
  unfold StripFoldAmbient.Shared
  decide +kernel

noncomputable def preparedInput (t : Fin 2) : reduced.Coloring Color :=
  (StripFoldAmbient.descend Original sourceRead sourceInjective StripHighPortExample.source_covers
    (toAmbient (state 0 (preparedPhase t))) (prepared_shared t)).comp quotientIso.symm.toHom

theorem prepared_readback (t : Fin 2) :
    StripFoldExample.readback (preparedInput t) = toAmbient (state 0 (preparedPhase t)) := by
  unfold StripFoldExample.readback preparedInput
  rw [inductionInput_roundtrip]
  exact StripFoldAmbient.readback_descend Original sourceRead sourceInjective
    StripHighPortExample.source_covers _ _

def observationSlots : Fin 5 → Fin 38 := ![8,34,32,33,31]
def observations (C : partialMap.Coloring Color) : Fin 5 → Color := fun i => C (observationSlots i)
def OneQueryReady (C : partialMap.Coloring Color) : Prop :=
  ∃ (a b : Color) (D : partialMap.Coloring Color),
    (∀ v, D v = C v ∨ D v = Equiv.swap a b (C v)) ∧
    ∃ K : Original.Coloring Color, ∀ v, K (includeVertex v) = D v

theorem not_ready_before : ¬ OneQueryReady (state 0 1) := by
  rintro ⟨a,b,D,query,restore⟩
  exact no_one_pair_restoration 0 1 a b D query restore

theorem ready_after : OneQueryReady (state 0 2) :=
  ⟨c1,c2,state 0 3,third_partial,reconstructed 0,reconstructed_agree 0⟩

/-- The five hole colours cannot be a complete observation of next-query
repair availability, even on two inputs from the same smaller sphere. -/
theorem no_colour_only_repair_observer :
    ¬ ∃ observe : (Fin 5 → Color) → Prop, ∀ C : partialMap.Coloring Color,
      observe (observations C) ↔ OneQueryReady C := by
  rintro ⟨observe,faithful⟩
  have same : observations (state 0 1) = observations (state 0 2) := by
    ext i
    exact silent_middle (observationSlots i) (by
      exact (by decide +kernel : ∀ i, observationSlots i ∈ observed) i)
  have yes := (faithful (state 0 2)).mpr ready_after
  rw [← same] at yes
  exact not_ready_before ((faithful (state 0 1)).mp yes)

def partialInput (C : reduced.Coloring Color) : partialMap.Coloring Color :=
  .mk (fun v => StripFoldExample.readback C ⟨includeVertex v,include_live v⟩) (by
    intro u v edge
    exact (StripFoldExample.readback C).valid edge)

theorem partial_prepared (t : Fin 2) :
    partialInput (preparedInput t) = state 0 (preparedPhase t) := by
  ext v
  change StripFoldExample.readback (preparedInput t) ⟨includeVertex v,include_live v⟩ = _
  rw [prepared_readback]
  change state 0 (preparedPhase t) (readVertex (includeVertex v)) = _
  rw [read_include]

/-- Restricting the domain to induction inputs from this smaller sphere
does not make the colour-only observation adequate. -/
theorem no_colour_only_observer_on_induction_inputs :
    ¬ ∃ observe : (Fin 5 → Color) → Prop, ∀ C : reduced.Coloring Color,
      observe (observations (partialInput C)) ↔ OneQueryReady (partialInput C) := by
  rintro ⟨observe,faithful⟩
  have before := faithful (preparedInput 0)
  have after := faithful (preparedInput 1)
  rw [partial_prepared] at before after
  change observe (observations (state 0 1)) ↔ OneQueryReady (state 0 1) at before
  change observe (observations (state 0 2)) ↔ OneQueryReady (state 0 2) at after
  have same : observations (state 0 1) = observations (state 0 2) := by
    ext i
    exact silent_middle (observationSlots i) ((by decide +kernel : ∀ i, observationSlots i ∈ observed) i)
  have yes := after.mpr ready_after
  rw [← same] at yes
  exact not_ready_before (before.mp yes)

end FourColor.StripFoldRepairExample
