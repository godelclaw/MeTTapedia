import Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw
import Mettapedia.GraphTheory.Kempe.PairDecomposition

/-! # Physical phases supplied by passive cuts

If every active edge has all its incidences on one side of a vertex region,
the other colour separates that region from its complement. Transposing
the two active colours inside the region is proper and is realized by
ordinary current Kempe components. Protected edges are fixed throughout
the history, provided their incidences lie outside the region.

At ordered cubic stars this phase reverses orientation exactly in the
region. The earlier cut accounting therefore gives its exact defect cost
and a strict decrease when old defects form a majority of the cut.

This is the passive-cut part of the circuit argument recalled by Ozeki,
*Kempe equivalence classes of cubic graphs embedded on the projective
plane*, section 6.1 (2019). No circuit, useful region, successful repair or
geometric coverage is assumed to have been found by this module.
-/

namespace Mettapedia.GraphTheory.FourColor.KempePassiveCut

open IncidenceKempeSwitch KempeDefectCutLaw KempeChainCertificate
open GoertzelV24ForkInterfaceSupport

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E U : Type*} [DecidableEq V] [DecidableEq E]
variable {inc : E → Finset V} {retained : Finset E}
variable (C : (graph inc retained).Coloring (Fin 3))
variable (r s : Fin 3) (region : V → Bool)

/-- Every edge carrying either active colour stays on one side of the
region. For ordinary two-ended edges, the cut therefore has passive colour. -/
def Passive : Prop :=
  ∀ e ∈ retained, C e = r ∨ C e = s →
    ∀ u ∈ inc e, ∀ v ∈ inc e, region u = region v

def selected (e : E) : Prop :=
  e ∈ retained ∧ ∃ v ∈ inc e, region v = true

def assignment (e : E) : Fin 3 :=
  if selected (inc := inc) (retained := retained) region e then Equiv.swap r s (C e) else C e

/-- At every retained incidence the same vertex choice governs the entire
star. Passive edges are fixed by the transposition on either side. -/
theorem at_vertex (passive : Passive C r s region)
    {e : E} (he : e ∈ retained) {v : V} (hv : v ∈ inc e) :
    assignment C r s region e =
      if region v then Equiv.swap r s (C e) else C e := by
  by_cases active : C e = r ∨ C e = s
  · have side : selected (inc := inc) (retained := retained) region e ↔ region v = true := by
      constructor
      · rintro ⟨_, u, hu, inside⟩
        exact (passive e he active u hu v hv).symm.trans inside
      · intro inside
        exact ⟨he, v, hv, inside⟩
    simp only [assignment, side]
  · have fixed := Equiv.swap_apply_of_ne_of_ne
      (fun h => active (Or.inl h)) (fun h => active (Or.inr h))
    simp only [assignment, fixed]
    split_ifs <;> rfl

theorem assignment_proper (passive : Passive C r s region) :
    Proper inc retained (assignment C r s region) := by
  rintro e he f hf different ⟨v, common⟩
  obtain ⟨hv, hfv⟩ := Finset.mem_inter.mp common
  rw [at_vertex C r s region passive he hv, at_vertex C r s region passive hf hfv]
  have unequal := C.valid (show (graph inc retained).Adj e f from
    ⟨different, he, hf, v, Finset.mem_inter.mpr ⟨hv, hfv⟩⟩)
  cases region v <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact unequal
  · exact fun equal => unequal ((Equiv.swap r s).injective equal)

def phase (passive : Passive C r s region) : (graph inc retained).Coloring (Fin 3) :=
  colouring inc retained (assignment C r s region) (assignment_proper C r s region passive)

theorem phase_apply (passive : Passive C r s region) (e : E) :
    phase C r s region passive e = assignment C r s region e := rfl

theorem pointwise (passive : Passive C r s region) (e : E) :
    phase C r s region passive e = C e ∨
      phase C r s region passive e = Equiv.swap r s (C e) := by
  rw [phase_apply, assignment]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem fixed_outside (passive : Passive C r s region) {e : E}
    (outside : ∀ v ∈ inc e, region v = false) :
    phase C r s region passive e = C e := by
  have unselected : ¬ selected (inc := inc) (retained := retained) region e := by
    rintro ⟨_, v, hv, inside⟩
    rw [outside v hv] at inside
    cases inside
  simp only [phase_apply, assignment, ite_eq_right unselected]

/-- Geometry supplies the whole phase without choosing a favourable
component. Every elementary component in this history avoids protection. -/
theorem avoiding [Fintype E] (passive : Passive C r s region) (boundary : Set E)
    (outside : ∀ e ∈ boundary, ∀ v ∈ inc e, region v = false) :
    Relation.ReflTransGen ((graph inc retained).KempeStepAvoiding boundary)
      C (phase C r s region passive) :=
  C.avoiding_of_pointwise_swap (phase C r s region passive) r s boundary
    (fun e he => (fixed_outside C r s region passive (outside e he)).symm)
    (pointwise C r s region passive)

theorem physical [Fintype E] (passive : Passive C r s region) :
    Nonempty (History C (phase C r s region passive)) :=
  nonempty_history_iff.mpr
    (C.mem_kempeClosure_of_pointwise_swap (phase C r s region passive) r s
      (pointwise C r s region passive))

section Stars
variable (star : V → Fin 3 → E)
  (star_mem : ∀ v i, star v i ∈ retained)
  (star_inc : ∀ v i, v ∈ inc (star v i))
  (star_injective : ∀ v, Function.Injective (star v))

include star_mem star_inc star_injective

theorem orientation_phase (passive : Passive C r s region) (different : r ≠ s) :
    orientation star (phase C r s region passive) = KempeDefectCutLaw.flip (orientation star C) region := by
  funext v
  unfold orientation KempeDefectCutLaw.flip
  rw [phase_apply, phase_apply, phase_apply]
  rw [at_vertex C r s region passive (star_mem v 0) (star_inc v 0),
    at_vertex C r s region passive (star_mem v 1) (star_inc v 1),
    at_vertex C r s region passive (star_mem v 2) (star_inc v 2)]
  cases h : region v
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact cyclicOrientation_swap _ _ _ _ _ different
      (star_distinct star star_mem star_inc star_injective C v (by decide))
      (star_distinct star star_mem star_inc star_injective C v (by decide))
      (star_distinct star star_mem star_inc star_injective C v (by decide))

theorem phase_count (passive : Passive C r s region) (different : r ≠ s)
    (edges : Finset U) (ends : U → V × V) :
    count edges ends (orientation star (phase C r s region passive)) =
      count edges ends (orientation star C) + cutSize edges ends region -
        2 * cutDefects edges ends (orientation star C) region := by
  rw [orientation_phase C r s region star star_mem star_inc star_injective passive different]
  exact count_flip _ _ _ _

/-- A passive cut with a strict majority of defects always supplies a
strictly cheaper field in the same actual Kempe class. -/
theorem strictly_decreases [Fintype E]
    (passive : Passive C r s region) (different : r ≠ s)
    (edges : Finset U) (ends : U → V × V)
    (majority : cutSize edges ends region <
      2 * cutDefects edges ends (orientation star C) region) :
    Nonempty (History C (phase C r s region passive)) ∧
      count edges ends (orientation star (phase C r s region passive)) <
        count edges ends (orientation star C) := by
  refine ⟨physical C r s region passive, ?_⟩
  rw [phase_count C r s region star star_mem star_inc star_injective passive different]
  omega

/-- Absolute class minimality forces every independently supplied passive
region to have at most half of its cut edges already defective. -/
theorem minimum_cut_bound [Fintype E]
    (passive : Passive C r s region) (different : r ≠ s)
    (edges : Finset U) (ends : U → V × V)
    (minimum : ∀ D : (graph inc retained).Coloring (Fin 3),
      Nonempty (History C D) → count edges ends (orientation star C) ≤
        count edges ends (orientation star D)) :
    2 * cutDefects edges ends (orientation star C) region ≤ cutSize edges ends region := by
  have lower := minimum _ (physical C r s region passive)
  rw [phase_count C r s region star star_mem star_inc star_injective passive different] at lower
  omega

end Stars
end
end KempePassiveCut
