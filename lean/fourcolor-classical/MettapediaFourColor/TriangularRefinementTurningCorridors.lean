import MettapediaFourColor.TriangularRefinementCorridorIndependence
import MettapediaFourColor.TriangularRefinementEdgeSupport

/-!
# Independent corridors through a shared coarse vertex

An incoming corridor and an outgoing corridor may meet at a coarse vertex.
Choose the outgoing triangular flank away from the incoming direction in
that vertex's link. The actual fine centres then remain independent. This
uses the coarse face support of fine edges as well as their weight bounds.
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
  (join : L.vertex (c, 1) = L.vertex (d, 0))
  (forward : L.vertex (c, 0) ≠ L.vertex (d, 1))
  (flank : L.vertex (c, 0) ≠ L.vertex (d, 2))

include cdist ddist join forward flank

theorem outgoing_incoming_weight (j : Fin m) (b : Bool) :
    faceReading L (corridorCentre (A := A) m d j b) (L.vertex (c, 0)) = 0 := by
  have first : L.vertex (d, 0) ≠ L.vertex (c, 0) := by
    rw [← join]
    exact cdist.ne (by decide)
  rw [corridor_centre_reading]
  cases b <;> simp [weight, first, Ne.symm forward, Ne.symm flank]

theorem incoming_outgoing_weight (i : Fin m) :
    faceReading L (corridorCentre (A := A) m c i true) (L.vertex (d, 1)) = 0 := by
  have second : L.vertex (c, 1) ≠ L.vertex (d, 1) := by
    rw [join]
    exact ddist.ne (by decide)
  simp [corridor_centre_reading, weight, forward, second]

theorem incoming_flank_weight (i : Fin m) :
    faceReading L (corridorCentre (A := A) m c i true) (L.vertex (d, 2)) = 0 := by
  have second : L.vertex (c, 1) ≠ L.vertex (d, 2) := by
    rw [join]
    exact ddist.ne (by decide)
  simp [corridor_centre_reading, weight, flank, second]

theorem turning_centres_distinct (i j : Fin m) (b e : Bool) :
    corridorCentre (A := A) m c i b ≠ corridorCentre (A := A) m d j e := by
  intro same
  have weights := congrArg (fun v => faceReading L v (L.vertex (c, 0))) same
  rw [centre_first_weight m L c cdist,
    outgoing_incoming_weight m L c d cdist ddist join forward flank] at weights
  have bound := i.isLt
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at weights <;> omega

theorem turning_centres_independent
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := 3 * m) A))
    (separated : ¬ ∃ t : C,
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (c, 0)) ∧
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (c, 1)) ∧
      (∃ s : Fin 3, L.vertex (t, s) = L.vertex (d, 2)))
    (i j : Fin m) (b e : Bool) :
    ¬ (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := 3 * m) A) two)).Adj
        (corridorCentre (A := A) m c i b) (corridorCentre (A := A) m d j e) := by
  intro adjacent
  cases b with
  | false =>
    have bound := (potential_adjacent_bound L (fun v => decide (v = L.vertex (c, 0)))
      two adjacent).1
    simp_rw [singleton_potential, centre_first_weight m L c cdist,
      outgoing_incoming_weight m L c d cdist ddist join forward flank] at bound
    have ib := i.isLt
    simp only [Bool.false_eq_true, ite_false] at bound
    omega
  | true =>
    cases e with
    | true =>
      have bound := (potential_adjacent_bound L (fun v => decide (v = L.vertex (d, 1)))
        two adjacent).2
      simp_rw [singleton_potential, centre_second_weight m L d ddist,
        incoming_outgoing_weight m L c d cdist ddist join forward flank] at bound
      simp only [ite_true] at bound
      omega
    | false =>
      obtain ⟨t, support⟩ := adjacent_readings_supported L two adjacent
      apply separated
      refine ⟨t, support _ (Or.inl ?_), support _ (Or.inr ?_), support _ (Or.inr ?_)⟩
      · rw [centre_first_weight m L c cdist]
        have ib := i.isLt
        simp only [ite_true]
        omega
      · rw [join, centre_first_weight m L d ddist]
        have jb := j.isLt
        simp only [Bool.false_eq_true, ite_false]
        omega
      · rw [centre_third_weight m L d ddist]
        decide

end
end FourColor.TriangularRefinementCoordinates
