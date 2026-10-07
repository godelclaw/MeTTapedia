import MettapediaFourColor.KempeAnchorSelection
import MettapediaFourColor.StripSourceDecision

/-!
# Coordinated component choices at two alternating cap gates

Both gates retain three anchor partners from one exterior matching.
Either a single component reconstructs the full source, or a pair chosen
from those anchors does so. The source witnesses come from the exact ear
relations. There is no stored list of matching layouts or colouring answers.

These two local gates are continuations for an alternating-cap entry law.
They do not supply occurrences or an unconditional smaller-map reduction.
-/

namespace FourColor.StripAlternatingGate

open Color StripSymbolicRepair KempeIntervalRepair KempeAnchorSelection

set_option maxRecDepth 65536

def boundary (s : Fin 2) : StripResponseSummary.Boundary :=
  if s = 0 then ![c0,c1,c0,c1,c3,c2,c3,c2,c3,c2,c3]
  else ![c0,c1,c0,c1,c3,c0,c2,c3,c1,c0,c1]

def word (s : Fin 2) (i : Fin 11) : Color :=
  boundary s i + boundary s ⟨(i.val + 1) % 11, by omega⟩

def colour (s : Fin 2) (i : Fin 11) : Color := EdgePerm.e321 (word s i)

def anchors (s : Fin 2) : Fin 3 → Fin 11 :=
  if s = 0 then ![0,4,6] else ![0,2,7]

theorem word_trace : ∀ s, List.ofFn (word s) = trace (List.ofFn (boundary s)) := by
  decide +kernel

theorem active_anchors : ∀ s,
    (∀ i, colour s i ≠ 0) ∧ ∀ t, colour s (anchors s t) ≠ c1 := by
  decide +kernel

def single (s : Fin 2) (i j : Fin 11) : Bool :=
  StripSourceDecision.direct ((List.ofFn (switch (colour s) i j)).map EdgePerm.e321)

def double (s : Fin 2) (r t : Fin 3) (p q : Fin 11) : Bool :=
  decide (r < t) && StripSourceDecision.direct
    ((List.ofFn (switch (switch (colour s) (anchors s r) p)
      (anchors s t) q)).map EdgePerm.e321)

set_option maxHeartbeats 10000000 in
-- The bounded joint-partner check retains the interval constraints.
/-- Only partner assignments compatible with the same matching reach the
source-relation check. The successful pair is computed from those partners;
the heartbeat allowance covers this bounded partner check. -/
theorem checked : (List.finRange 2).all (fun s =>
    (List.finRange 11).all fun p0 =>
      !feasible (colour s) ((anchors s) ∘ ![0]) ![p0] ||
    (List.finRange 11).all fun p1 =>
      !feasible (colour s) ((anchors s) ∘ ![0,1]) ![p0,p1] ||
    (List.finRange 11).all fun p2 =>
      !feasible (colour s) (anchors s) ![p0,p1,p2] ||
        !KempeIntervalMatching.possible (active (colour s))
          (allowed (single s) (anchors s) ![p0,p1,p2]) 0 11 ||
        successful (double s) ![p0,p1,p2]) = true := by
  decide +kernel

theorem select (s : Fin 2) (p : Fin 3 → Fin 11)
    (hf : feasible (colour s) (anchors s) p = true)
    (h : successful (double s) p = false) :
    KempeIntervalMatching.possible (active (colour s))
      (allowed (single s) (anchors s) p) 0 11 = false := by
  have hp : ![p 0,p 1,p 2] = p := by funext i; fin_cases i <;> rfl
  have hp1 : p ∘ ![(0 : Fin 3)] = ![p 0] := by funext i; fin_cases i; rfl
  have hp2 : p ∘ ![(0 : Fin 3),1] = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
  have hf1 := feasible_reindex (colour s) (anchors s) p ![0] hf
  have hf2 := feasible_reindex (colour s) (anchors s) p ![0,1] hf
  rw [hp1] at hf1
  rw [hp2] at hf2
  have hc := List.all_eq_true.mp checked s (List.mem_finRange s)
  have hc := List.all_eq_true.mp hc (p 0) (List.mem_finRange (p 0))
  simp only [hf1, Bool.not_true, Bool.false_or] at hc
  have hc := List.all_eq_true.mp hc (p 1) (List.mem_finRange (p 1))
  simp only [hf2, Bool.not_true, Bool.false_or] at hc
  have hc := List.all_eq_true.mp hc (p 2) (List.mem_finRange (p 2))
  rw [hp] at hc
  simpa [hf, h] using hc

/-- The two chosen components are read from the original matching. Every
answer reconstructs all eight source vertices in the same exterior. -/
theorem source_repair (s : Fin 2) : KempeCoclosure Terminal (List.ofFn (word s)) := by
  apply kempeCoclosure_of_map EdgePerm.e321
  change KempeCoclosure Terminal (List.ofFn (colour s))
  apply KempeAnchorSelection.coclosure (colour s) (active_anchors s).1
    (anchors s) (active_anchors s).2 (single s) (double s)
  · intro i j h
    apply kempeCoclosure_of_map EdgePerm.e321
    exact direct_coclosure ((StripSourceDecision.direct_correct _).mp h)
  · intro r t p q h
    apply kempeCoclosure_of_map EdgePerm.e321
    exact direct_coclosure ((StripSourceDecision.direct_correct _).mp
      (Bool.and_eq_true_iff.mp h).2)
  · exact select s

theorem boundary_repair (s : Fin 2) :
    KempeCoclosure Terminal (trace (List.ofFn (boundary s))) := by
  rw [← word_trace]
  exact source_repair s

end FourColor.StripAlternatingGate
