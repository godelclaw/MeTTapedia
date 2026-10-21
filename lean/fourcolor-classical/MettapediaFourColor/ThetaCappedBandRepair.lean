import MettapediaFourColor.ThetaCappedBandQuotient
import MettapediaFourColor.ThetaCappedBandBase
import MettapediaFourColor.ThetaWheelJointRepair

/-!
# Closed compatible colouring reconstruction for the coupled-cap class

Every complete field of the actual next geometric state reconstructs
the previous state. Both cap operations preserve the same full exterior
witness. The number of full caps decreases independently of annular
length, and the terminal state has its uniform constructive colouring.
Spherical embeddings and actual carrier descent are separate obligations.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

noncomputable section

theorem left_quotient_observation (right : Bool) (n : ℕ) (v : Vertex true right n) :
    leftQuotientIso right n ((leftOccurrence right n).quotient v) = leftProject right n v :=
  SingleClusterProjection.value_quotient (leftOccurrence right n).cluster (.inl (.inl 0))
    ((left_cluster_iff right n _).mpr (by change (0 : Cap true).val < 20; decide +kernel))
    (leftProject right n) (left_fibres right n) v

theorem right_quotient_observation (left : Bool) (n : ℕ) (v : Vertex left true n) :
    rightQuotientIso left n ((rightOccurrence left n).quotient v) = rightProject left n v :=
  SingleClusterProjection.value_quotient (rightOccurrence left n).cluster (.inl (.inr 0))
    ((right_cluster_iff left n _).mpr (by change (0 : Cap true).val < 20; decide +kernel))
    (rightProject left n) (right_fibres left n) v

theorem reconstruct_left (right : Bool) (n : ℕ) (C : (graph false right n).Coloring Color) :
    ∃ full : (graph true right n).Coloring Color,
      ∀ v, v ∉ (leftOccurrence right n).active → full v = C (leftProject right n v) := by
  let source := C.comp (leftQuotientIso right n).toHom
  obtain ⟨full,unchanged⟩ := ThetaWheelJointRepair.reconstruct (leftOccurrence right n) source
  refine ⟨full,?_⟩
  intro v outside
  rw [unchanged v outside]
  change C (leftQuotientIso right n ((leftOccurrence right n).quotient v)) = _
  rw [left_quotient_observation]

theorem reconstruct_right (left : Bool) (n : ℕ) (C : (graph left false n).Coloring Color) :
    ∃ full : (graph left true n).Coloring Color,
      ∀ v, v ∉ (rightOccurrence left n).active → full v = C (rightProject left n v) := by
  let source := C.comp (rightQuotientIso left n).toHom
  obtain ⟨full,unchanged⟩ := ThetaWheelJointRepair.reconstruct (rightOccurrence left n) source
  refine ⟨full,?_⟩
  intro v outside
  rw [unchanged v outside]
  change C (rightQuotientIso left n ((rightOccurrence left n).quotient v)) = _
  rw [right_quotient_observation]

/-- The class is specified geometrically. Its proof decreases the
number of full caps, with one unbounded constructive terminal family. -/
theorem colourable (left right : Bool) (n : ℕ) :
    Nonempty ((graph left right n).Coloring Color) := by
  cases left
  · cases right
    · exact ⟨baseColouring n⟩
    · obtain ⟨full,_⟩ := reconstruct_right false n (baseColouring n)
      exact ⟨full⟩
  · cases right
    · obtain ⟨full,_⟩ := reconstruct_left false n (baseColouring n)
      exact ⟨full⟩
    · obtain ⟨middle,_⟩ := reconstruct_right false n (baseColouring n)
      obtain ⟨full,_⟩ := reconstruct_left true n middle
      exact ⟨full⟩

/-- Two successive actual quotient operations reconstruct from the
same supplied terminal field, for every length and every such field. -/
theorem two_step (n : ℕ) (C : (graph false false n).Coloring Color) :
    ∃ middle : (graph false true n).Coloring Color,
    ∃ full : (graph true true n).Coloring Color,
      (∀ v, v ∉ (rightOccurrence false n).active →
        middle v = C (rightProject false n v)) ∧
      (∀ v, v ∉ (leftOccurrence true n).active →
        full v = middle (leftProject true n v)) := by
  obtain ⟨middle,second⟩ := reconstruct_right false n C
  obtain ⟨full,first⟩ := reconstruct_left true n middle
  exact ⟨middle,full,second,first⟩

def pieces (left right : Bool) : ℕ := left.toNat + right.toNat

theorem left_progress (right : Bool) : pieces false right < pieces true right := by
  cases right <;> decide +kernel

theorem right_progress (left : Bool) : pieces left false < pieces left true := by
  cases left <;> decide +kernel

theorem two_step_sizes (n : ℕ) :
    Fintype.card (Vertex true true n) = 72 + 16 * n ∧
    Fintype.card (Vertex false true n) = 53 + 16 * n ∧
    Fintype.card (Vertex false false n) = 34 + 16 * n := by
  simp [vertex_count,capSize]
  omega

end
end FourColor.ThetaCappedBand
