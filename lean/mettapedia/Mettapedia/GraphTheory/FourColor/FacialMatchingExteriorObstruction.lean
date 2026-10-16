import Mettapedia.GraphTheory.FourColor.FacialMatchingOddCycleObstruction
import Mettapedia.GraphTheory.Kempe.OddCycleColourHit

/-! # Two exterior circuits force compensating matching changes

Both odd circuits left by the preserved facial matching flip are wholly in
the cut-open exterior. A proper exterior endpoint that performs the flip
must add a passive-colour edge outside the face on each of these disjoint
circuits. This remains necessary when intermediate colourings leave the
smaller-path relation, and at arbitrary history length.

The source incidence and initial field are reused. The only additional
literal data are the twenty-five edge identifiers of the second circuit.
No permanent-class obstruction or universal L0 refutation is asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.FacialMatchingExteriorObstruction

open _root_.SimpleGraph L0SourceParityReturnObstruction

def faceEdges : Finset Edge := {0,15,17,40,68,1}

def flippedPassive (e : Edge) : Prop :=
  if e ∈ faceEdges then initialAssignment e ≠ 1 else initialAssignment e = 1

instance (e : Edge) : Decidable (flippedPassive e) := by
  unfold flippedPassive
  infer_instance

def sourceEdge (e : Edge) : SourceEdge := e.castLE (by decide)

/-- The proposed matching is the literal restriction of the already
checked source matching, on the same edge identifiers. -/
theorem flipped_matching_reads_source : ∀ e,
    flippedPassive e ↔ FacialMatchingOddCycleObstruction.flippedPassive (sourceEdge e) := by
  decide +kernel

def nineEdges : Fin 9 → Edge := ![4,36,37,39,40,48,47,49,5]
def twentyFiveEdges : Fin 25 → Edge :=
  ![1,67,65,63,53,52,10,9,33,34,42,13,11,14,44,29,28,32,55,75,74,72,71,69,2]

private theorem nine_adjacent : ∀ i j : Fin 9, (cycleGraph 9).Adj i j →
    exterior.Adj (nineEdges i) (nineEdges j) := by decide +kernel

private theorem twenty_five_adjacent : ∀ i j : Fin 25, (cycleGraph 25).Adj i j →
    exterior.Adj (twentyFiveEdges i) (twentyFiveEdges j) := by decide +kernel

def nineHom : cycleGraph 9 →g exterior where
  toFun := nineEdges
  map_rel' := fun {i j} h => nine_adjacent i j h

def twentyFiveHom : cycleGraph 25 →g exterior where
  toFun := twentyFiveEdges
  map_rel' := fun {i j} h => twenty_five_adjacent i j h

theorem cycles_disjoint : ∀ i j, nineEdges i ≠ twentyFiveEdges j := by decide +kernel
theorem nine_avoids_matching : ∀ i, ¬ flippedPassive (nineEdges i) := by decide +kernel
theorem twenty_five_avoids_matching : ∀ i, ¬ flippedPassive (twentyFiveEdges i) := by
  decide +kernel

/-- No proper exterior endpoint realizes the isolated matching flip.
No completion through the removed path is assumed. -/
theorem no_exterior_field (D : Field)
    (matching : ∀ e, D e = 1 ↔
      FacialMatchingOddCycleObstruction.flippedPassive (sourceEdge e)) : False := by
  obtain ⟨i,hit⟩ := D.odd_cycle_colour_hit (by decide) (by decide) nineHom 1
  exact nine_avoids_matching i ((flipped_matching_reads_source _).mpr ((matching _).mp hit))

private theorem compensation (D : Field)
    (onFace : ∀ e ∈ faceEdges, D e = 1 ↔ initialAssignment e ≠ 1)
    (e : Edge) (avoid : ¬ flippedPassive e) (hit : D e = 1) :
    e ∉ faceEdges ∧ initialAssignment e ≠ 1 ∧ D e = 1 := by
  have outside : e ∉ faceEdges := by
    intro inside
    apply avoid
    simpa [flippedPassive,inside] using (onFace e inside).mp hit
  refine ⟨outside,?_,hit⟩
  simpa [flippedPassive,outside] using avoid

/-- Performing the prescribed change on the face forces two distinct
passive-colour additions elsewhere, one on each literal odd circuit. -/
theorem two_exterior_compensations (D : Field)
    (onFace : ∀ e ∈ faceEdges, D e = 1 ↔ initialAssignment e ≠ 1) :
    ∃ i : Fin 9, ∃ j : Fin 25,
      nineEdges i ≠ twentyFiveEdges j ∧
      nineEdges i ∉ faceEdges ∧ twentyFiveEdges j ∉ faceEdges ∧
      initialAssignment (nineEdges i) ≠ 1 ∧
      initialAssignment (twentyFiveEdges j) ≠ 1 ∧
      D (nineEdges i) = 1 ∧ D (twentyFiveEdges j) = 1 := by
  obtain ⟨i,hitI⟩ := D.odd_cycle_colour_hit (by decide) (by decide) nineHom 1
  obtain ⟨j,hitJ⟩ := D.odd_cycle_colour_hit (by decide) (by decide) twentyFiveHom 1
  obtain ⟨outsideI,oldI,_⟩ := compensation D onFace _ (nine_avoids_matching i) hitI
  obtain ⟨outsideJ,oldJ,_⟩ := compensation D onFace _ (twenty_five_avoids_matching j) hitJ
  exact ⟨i,j,cycles_disjoint i j,outsideI,outsideJ,oldI,oldJ,hitI,hitJ⟩

end Mettapedia.GraphTheory.FourColor.FacialMatchingExteriorObstruction
