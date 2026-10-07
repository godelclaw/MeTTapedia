import MettapediaFourColor.StripAlternatingGate
import MettapediaFourColor.StripPinchedRepair
import MettapediaFourColor.AdjacentCapSourceRepair

/-!
# A shared entry law for the three alternating-cap inputs

The three left caps use one retained-anchor selection argument. A selected
answer either has a proved symbolic continuation or enters one of two
alternating gates. Each gate then reconstructs the complete source.
Every stage keeps the same exterior predicate, although a later stage may
read a fresh matching after the earlier boundary update.

The input domain is explicit. Automatic supply by a smaller replacement,
independent occurrence supply and universal coverage are not asserted.
-/

namespace FourColor.StripAlternatingEntry

open Color StripResponseSummary StripSymbolicRepair
open KempeIntervalRepair KempeAnchorSelection

set_option maxRecDepth 65536

def left (l : Fin 3) (i : Fin 3) : Color :=
  EdgePerm.e321 (AdjacentCapSourceRepair.left l i)

def boundary (l : Fin 3) : Boundary :=
  ![c0,c1,c0,c1,c2,left l 0,left l 1,left l 2,c1,c3,c1]

def word (l : Fin 3) (i : Fin 11) : Color :=
  boundary l i + boundary l ⟨(i.val + 1) % 11, by omega⟩

def colour (l : Fin 3) (i : Fin 11) : Color := EdgePerm.e231 (word l i)

def anchors (l : Fin 3) : Fin 4 → Fin 11 :=
  if l = 0 then ![0,2,7,9] else if l = 1 then ![0,2,0,2] else ![0,2,6,7]

theorem word_trace : ∀ l, List.ofFn (word l) = trace (List.ofFn (boundary l)) := by
  decide +kernel

theorem active_anchors : ∀ l,
    (∀ i, colour l i ≠ 0) ∧ ∀ t, colour l (anchors l t) ≠ c1 := by
  decide +kernel

def Gate (et : List Color) : Prop :=
  ∃ g : EdgePerm, ∃ s : Fin 2, et.map g = List.ofFn (StripAlternatingGate.word s)

instance (et : List Color) : Decidable (Gate et) := by unfold Gate; infer_instance

def Ready (et : List Color) : Prop := StripPinchedRepair.Ready et ∨ Gate et

instance (et : List Color) : Decidable (Ready et) := by unfold Ready; infer_instance

/-- The gate reads its new matching in the same exterior, rather than
combining a new independent exterior answer with the old one. -/
theorem ready_coclosure {et : List Color} (h : Ready et) : KempeCoclosure Terminal et := by
  rcases h with prior | ⟨g,s,same⟩
  · exact StripPinchedRepair.ready_coclosure prior
  · apply kempeCoclosure_of_map g
    rw [same]
    exact StripAlternatingGate.source_repair s

def testReady (et : List Color) : Bool :=
  decide (StripPinchedRepair.Symbolic et ∨ Gate et) || StripSourceDecision.direct et

theorem testReady_correct (et : List Color) : testReady et = true ↔ Ready et := by
  simp only [testReady, Bool.or_eq_true, decide_eq_true_eq,
    StripSourceDecision.direct_correct, Ready, StripPinchedRepair.Ready]
  tauto

def single (l : Fin 3) (i j : Fin 11) : Bool :=
  testReady ((List.ofFn (switch (colour l) i j)).map EdgePerm.e312)

def double (l : Fin 3) (r t : Fin 4) (p q : Fin 11) : Bool :=
  decide (r < t ∧ (l ≠ 1 ∨ t < 2)) &&
    testReady ((List.ofFn (switch (switch (colour l) (anchors l r) p)
      (anchors l t) q)).map EdgePerm.e312)

set_option maxHeartbeats 20000000 in
-- The bounded four-anchor check retains partners from one exterior.
/-- A finite check of joint partners and source relations. Its heartbeat
allowance covers the bounded four-anchor check. It stores no matching
layouts, move histories or complete source-colouring witnesses. -/
theorem checked : (List.finRange 3).all (fun l =>
    (List.finRange 11).all fun p0 =>
      !feasible (colour l) ((anchors l) ∘ ![0]) ![p0] ||
    (List.finRange 11).all fun p1 =>
      !feasible (colour l) ((anchors l) ∘ ![0,1]) ![p0,p1] ||
    (List.finRange 11).all fun p2 =>
      !feasible (colour l) ((anchors l) ∘ ![0,1,2]) ![p0,p1,p2] ||
    (List.finRange 11).all fun p3 =>
      !feasible (colour l) (anchors l) ![p0,p1,p2,p3] ||
        !KempeIntervalMatching.possible (active (colour l))
          (allowed (single l) (anchors l) ![p0,p1,p2,p3]) 0 11 ||
        successful (double l) ![p0,p1,p2,p3]) = true := by
  decide +kernel

theorem select (l : Fin 3) (p : Fin 4 → Fin 11)
    (hf : feasible (colour l) (anchors l) p = true)
    (h : successful (double l) p = false) :
    KempeIntervalMatching.possible (active (colour l))
      (allowed (single l) (anchors l) p) 0 11 = false := by
  have hp : ![p 0,p 1,p 2,p 3] = p := by funext i; fin_cases i <;> rfl
  have hp1 : p ∘ ![(0 : Fin 4)] = ![p 0] := by funext i; fin_cases i; rfl
  have hp2 : p ∘ ![(0 : Fin 4),1] = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
  have hp3 : p ∘ ![(0 : Fin 4),1,2] = ![p 0,p 1,p 2] := by funext i; fin_cases i <;> rfl
  have hf1 := feasible_reindex (colour l) (anchors l) p ![0] hf
  have hf2 := feasible_reindex (colour l) (anchors l) p ![0,1] hf
  have hf3 := feasible_reindex (colour l) (anchors l) p ![0,1,2] hf
  rw [hp1] at hf1
  rw [hp2] at hf2
  rw [hp3] at hf3
  have hc := List.all_eq_true.mp checked l (List.mem_finRange l)
  have hc := List.all_eq_true.mp hc (p 0) (List.mem_finRange (p 0))
  simp only [hf1, Bool.not_true, Bool.false_or] at hc
  have hc := List.all_eq_true.mp hc (p 1) (List.mem_finRange (p 1))
  simp only [hf2, Bool.not_true, Bool.false_or] at hc
  have hc := List.all_eq_true.mp hc (p 2) (List.mem_finRange (p 2))
  simp only [hf3, Bool.not_true, Bool.false_or] at hc
  have hc := List.all_eq_true.mp hc (p 3) (List.mem_finRange (p 3))
  rw [hp] at hc
  simpa [hf,h] using hc

theorem source_repair (l : Fin 3) : KempeCoclosure Terminal (List.ofFn (word l)) := by
  apply kempeCoclosure_of_map EdgePerm.e231
  change KempeCoclosure Terminal (List.ofFn (colour l))
  apply KempeAnchorSelection.coclosure (colour l) (active_anchors l).1
    (anchors l) (active_anchors l).2 (single l) (double l)
  · intro i j h
    apply kempeCoclosure_of_map EdgePerm.e312
    exact ready_coclosure ((testReady_correct _).mp h)
  · intro r t p q h
    apply kempeCoclosure_of_map EdgePerm.e312
    exact ready_coclosure ((testReady_correct _).mp (Bool.and_eq_true_iff.mp h).2)
  · exact select l

theorem boundary_repair (l : Fin 3) :
    KempeCoclosure Terminal (trace (List.ofFn (boundary l))) := by
  rw [← word_trace]
  exact source_repair l

/-- The original right cap is (0,3,0,3); the left cap remains a parameter. -/
def original (l : Fin 3) : Boundary :=
  ![c0,c3,c0,c3,c2,AdjacentCapSourceRepair.left l 0,
    AdjacentCapSourceRepair.left l 1,AdjacentCapSourceRepair.left l 2,c3,c1,c3]

theorem original_trace : ∀ l,
    (trace (List.ofFn (original l))).map EdgePerm.e321 = List.ofFn (word l) := by
  decide +kernel

theorem original_repair (l : Fin 3) :
    KempeCoclosure Terminal (trace (List.ofFn (original l))) := by
  apply kempeCoclosure_of_map EdgePerm.e321
  rw [original_trace]
  exact source_repair l

end FourColor.StripAlternatingEntry
