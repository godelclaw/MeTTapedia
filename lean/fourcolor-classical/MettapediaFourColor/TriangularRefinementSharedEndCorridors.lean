import MettapediaFourColor.TriangularRefinementTurningCorridors

/-!
# Corridors meeting with either native orientation

Two incident coarse edges can select triangular cells with a common first
or a common last corner. The following laws cover those two cases without
reflecting a cell's cyclic order. Separation of the occupied link directions
keeps the actual fine centres independent.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} (m : ℕ) [NeZero m]
  (L : Labels (V := V) A) (c d : C)
  (cdist : Function.Injective (fun s => L.vertex (c, s)))
  (ddist : Function.Injective (fun s => L.vertex (d, s)))

private theorem absent_weight (v : V)
    (h0 : L.vertex (d, 0) ≠ v) (h1 : L.vertex (d, 1) ≠ v)
    (h2 : L.vertex (d, 2) ≠ v) (j : Fin m) (b : Bool) :
    faceReading L (corridorCentre (A := A) m d j b) v = 0 := by
  rw [corridor_centre_reading]
  cases b <;> simp [weight, h0, h1, h2]

include cdist ddist

theorem common_last_centres_distinct
    (join : L.vertex (c, 1) = L.vertex (d, 1))
    (apart : L.vertex (c, 0) ≠ L.vertex (d, 0))
    (cross : L.vertex (c, 0) ≠ L.vertex (d, 2))
    (i j : Fin m) (b e : Bool) :
    corridorCentre (A := A) m c i b ≠ corridorCentre (A := A) m d j e := by
  have one : L.vertex (d, 1) ≠ L.vertex (c, 0) := by
    rw [← join]
    exact cdist.ne (by decide)
  intro same
  have weights := congrArg (fun v => faceReading L v (L.vertex (c, 0))) same
  rw [centre_first_weight m L c cdist,
    absent_weight m L d _ (Ne.symm apart) one (Ne.symm cross)] at weights
  have bound := i.isLt
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at weights <;> omega

theorem common_last_centres_independent
    (join : L.vertex (c, 1) = L.vertex (d, 1))
    (apart : L.vertex (c, 0) ≠ L.vertex (d, 0))
    (cross : L.vertex (c, 0) ≠ L.vertex (d, 2))
    (reverseCross : L.vertex (d, 0) ≠ L.vertex (c, 2))
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := 3 * m) A))
    (separated : ¬ ∃ t : C,
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (c, 0)) ∧
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (c, 1)) ∧
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (d, 0)))
    (i j : Fin m) (b e : Bool) :
    ¬ (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := 3 * m) A) two)).Adj
        (corridorCentre (A := A) m c i b) (corridorCentre (A := A) m d j e) := by
  have one : L.vertex (d, 1) ≠ L.vertex (c, 0) := by
    rw [← join]
    exact cdist.ne (by decide)
  have otherOne : L.vertex (c, 1) ≠ L.vertex (d, 0) := by
    rw [join]
    exact ddist.ne (by decide)
  intro adjacent
  cases b with
  | false =>
    have bound := (potential_adjacent_bound L (fun v => decide (v = L.vertex (c, 0)))
      two adjacent).1
    simp_rw [singleton_potential, centre_first_weight m L c cdist,
      absent_weight m L d _ (Ne.symm apart) one (Ne.symm cross)] at bound
    have ib := i.isLt
    simp only [Bool.false_eq_true, ite_false] at bound
    omega
  | true =>
    cases e with
    | false =>
      have bound := (potential_adjacent_bound L (fun v => decide (v = L.vertex (d, 0)))
        two adjacent).2
      simp_rw [singleton_potential, centre_first_weight m L d ddist,
        absent_weight m L c _ apart otherOne (Ne.symm reverseCross)] at bound
      have jb := j.isLt
      simp only [Bool.false_eq_true, ite_false] at bound
      omega
    | true =>
      obtain ⟨t, support⟩ := adjacent_readings_supported L two adjacent
      apply separated
      refine ⟨t, support _ (Or.inl ?_), support _ (Or.inl ?_), support _ (Or.inr ?_)⟩
      · rw [centre_first_weight m L c cdist]
        have ib := i.isLt
        simp only [ite_true]
        omega
      · rw [centre_second_weight m L c cdist]
        simp
      · rw [centre_first_weight m L d ddist]
        have jb := j.isLt
        simp only [ite_true]
        omega

theorem common_first_centres_distinct
    (join : L.vertex (c, 0) = L.vertex (d, 0))
    (apart : L.vertex (c, 1) ≠ L.vertex (d, 1))
    (cross : L.vertex (c, 1) ≠ L.vertex (d, 2))
    (reverseCross : L.vertex (c, 2) ≠ L.vertex (d, 1))
    (flanks : L.vertex (c, 2) ≠ L.vertex (d, 2))
    (i j : Fin m) (b e : Bool) :
    corridorCentre (A := A) m c i b ≠ corridorCentre (A := A) m d j e := by
  intro same
  cases b with
  | false =>
    have zero : L.vertex (d, 0) ≠ L.vertex (c, 2) := by
      rw [← join]
      exact cdist.ne (by decide)
    have weights := congrArg (fun v => faceReading L v (L.vertex (c, 2))) same
    rw [centre_third_weight m L c cdist,
      absent_weight m L d _ zero (Ne.symm reverseCross) (Ne.symm flanks)] at weights
    simp at weights
  | true =>
    have zero : L.vertex (d, 0) ≠ L.vertex (c, 1) := by
      rw [← join]
      exact cdist.ne (by decide)
    have weights := congrArg (fun v => faceReading L v (L.vertex (c, 1))) same
    rw [centre_second_weight m L c cdist,
      absent_weight m L d _ zero (Ne.symm apart) (Ne.symm cross)] at weights
    simp at weights

theorem common_first_centres_independent
    (join : L.vertex (c, 0) = L.vertex (d, 0))
    (apart : L.vertex (c, 1) ≠ L.vertex (d, 1))
    (cross : L.vertex (c, 1) ≠ L.vertex (d, 2))
    (reverseCross : L.vertex (c, 2) ≠ L.vertex (d, 1))
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := 3 * m) A))
    (separated : ¬ ∃ t : C,
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (c, 0)) ∧
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (c, 2)) ∧
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (d, 2)))
    (i j : Fin m) (b e : Bool) :
    ¬ (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := 3 * m) A) two)).Adj
        (corridorCentre (A := A) m c i b) (corridorCentre (A := A) m d j e) := by
  have zero : L.vertex (d, 0) ≠ L.vertex (c, 1) := by
    rw [← join]
    exact cdist.ne (by decide)
  have otherZero : L.vertex (c, 0) ≠ L.vertex (d, 1) := by
    rw [join]
    exact ddist.ne (by decide)
  intro adjacent
  cases b with
  | true =>
    have bound := (potential_adjacent_bound L (fun v => decide (v = L.vertex (c, 1)))
      two adjacent).1
    simp_rw [singleton_potential, centre_second_weight m L c cdist,
      absent_weight m L d _ zero (Ne.symm apart) (Ne.symm cross)] at bound
    simp only [ite_true] at bound
    omega
  | false =>
    cases e with
    | true =>
      have bound := (potential_adjacent_bound L (fun v => decide (v = L.vertex (d, 1)))
        two adjacent).2
      simp_rw [singleton_potential, centre_second_weight m L d ddist,
        absent_weight m L c _ otherZero apart reverseCross] at bound
      simp only [ite_true] at bound
      omega
    | false =>
      obtain ⟨t, support⟩ := adjacent_readings_supported L two adjacent
      apply separated
      refine ⟨t, support _ (Or.inl ?_), support _ (Or.inl ?_), support _ (Or.inr ?_)⟩
      · rw [centre_first_weight m L c cdist]
        have ib := i.isLt
        simp only [Bool.false_eq_true, ite_false]
        omega
      · rw [centre_third_weight m L c cdist]
        decide
      · rw [centre_third_weight m L d ddist]
        decide

end
end FourColor.TriangularRefinementCoordinates
