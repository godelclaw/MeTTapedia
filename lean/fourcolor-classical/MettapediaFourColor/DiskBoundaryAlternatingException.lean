import MettapediaFourColor.DiskBoundaryInteriorInterval
import MettapediaFourColor.EvenWheelAlternatingPorts

/-!
# Independent alternating attachments through a low boundary exception

In an even triangular disk boundary, port zero may have degree two.
Every other port has degree three or four. The even positions, including
the exception, are independent. Chord descent runs entirely inside the
positive interval, and the exceptional star has only its two boundary
darts. No finite boundary-word or colouring table is used.
-/
namespace FourColor.DiskBoundaryAlternatingException

open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble IndexedTriangularDisk EulerianSphere
open DiskBoundaryChordExclusion
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) {m : ℕ} (C : Cap R (step (2 * m + 3)))
  (two : degree R (C.port 0) = 2)
  (lower : ∀ i, i ≠ 0 → 3 ≤ degree R (C.port i))
  (upper : ∀ i, i ≠ 0 → degree R (C.port i) ≤ 4)

include two in
theorem zero_star (d : R.D) (source : R.vertOf d = C.port 0) :
    d = edge R C 0 ∨ d = finish R C 0 := by
  have cycle := DiskBoundaryChordInterval.star R C (C.port 0)
  have member : edge R C 0 ∈ R.dartsAt (C.port 0) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,edge_source]
  have atD : d ∈ R.dartsAt (C.port 0) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,source]
  obtain ⟨k,bound,value⟩ := cycle.exists_pow_eq member atD
  change k < degree R (C.port 0) at bound
  rw [two] at bound
  have period := cycle.pow_card_apply member
  change (R.rho ^ degree R (C.port 0)) (edge R C 0) = edge R C 0 at period
  rw [two] at period
  have middle : R.rho (edge R C 0) = finish R C 0 := by
    apply R.rho.injective
    simpa only [pow_two,Perm.mul_apply,forward] using period
  rcases (show k = 0 ∨ k = 1 by omega) with zero | one
  · exact Or.inl (by simpa only [zero,pow_zero,Perm.one_apply] using value.symm)
  · exact Or.inr (by simpa only [one,pow_one,middle] using value.symm)

private theorem relation {i j : Fin (2 * m + 6)}
    (next : j = i - 1 ∨ j = i + 1) : (cycleGraph (2 * m + 6)).Adj i j := by
  have step : i = j + 1 ∨ j = i + 1 := next.imp
    (fun previous => (sub_eq_iff_eq_add.mp previous.symm)) id
  simpa only [cycleGraph_adj,sub_eq_iff_eq_add,add_comm] using step

theorem selected_margin (i : Fin (2 * m + 6))
    (chosen : i ∈ EvenWheelAlternatingPorts.selected m) : i.val + 1 < 2 * m + 6 := by
  have parity : i.val % 2 = 0 := (Finset.mem_filter.mp chosen).2
  have bound := i.isLt
  omega

include two in
theorem zero_edges (j : Fin (2 * m + 6))
    (adjacent : (rotationPrimalGraph R).Adj (C.port 0) (C.port j)) :
    (cycleGraph (2 * m + 6)).Adj 0 j := by
  obtain ⟨d,source,target⟩ := adjacent
  rcases zero_star R C two d source with atEdge | atFinish
  · rw [atEdge,edge_target] at target
    exact relation (Or.inl (C.port.injective target.symm))
  · rw [atFinish,finish_target] at target
    exact relation (Or.inr (C.port.injective target.symm))

include lower upper in
theorem positive_edges (i j : Fin (2 * m + 6)) (awayI : i ≠ 0) (awayJ : j ≠ 0)
    (chosenI : i ∈ EvenWheelAlternatingPorts.selected m)
    (chosenJ : j ∈ EvenWheelAlternatingPorts.selected m)
    (adjacent : (rotationPrimalGraph R).Adj (C.port i) (C.port j)) :
    (cycleGraph (2 * m + 6)).Adj i j := by
  have positiveI : 1 ≤ i.val := by
    by_contra small
    exact awayI (Fin.ext (by simp only [Fin.val_zero]; omega))
  have positiveJ : 1 ≤ j.val := by
    by_contra small
    exact awayJ (Fin.ext (by simp only [Fin.val_zero]; omega))
  obtain ⟨d,source,target⟩ := adjacent
  rcases le_total i.val j.val with forward | backward
  · rcases DiskBoundaryInteriorInterval.ordered R C lower upper (j.val-i.val) i j d
      positiveI (by omega) (selected_margin j chosenJ) source target with atEdge | atFinish
    · rw [atEdge,edge_target] at target
      exact relation (Or.inl (C.port.injective target.symm))
    · rw [atFinish,finish_target] at target
      exact relation (Or.inr (C.port.injective target.symm))
  · have reverseTarget : R.vertOf (R.alpha (R.alpha d)) = C.port i := by
      rwa [R.alpha_involutive]
    rcases DiskBoundaryInteriorInterval.ordered R C lower upper (i.val-j.val) j i (R.alpha d)
      positiveJ (by omega) (selected_margin i chosenI) target reverseTarget
      with atEdge | atFinish
    · rw [atEdge,edge_target] at reverseTarget
      exact (relation (Or.inl (C.port.injective reverseTarget.symm))).symm
    · rw [atFinish,finish_target] at reverseTarget
      exact (relation (Or.inr (C.port.injective reverseTarget.symm))).symm

include two lower upper in
theorem independent : ∀ i ∈ EvenWheelAlternatingPorts.selected m,
    ∀ j ∈ EvenWheelAlternatingPorts.selected m,
      ¬ (rotationPrimalGraph R).Adj (C.port i) (C.port j) := by
  intro i chosenI j chosenJ adjacent
  apply EvenWheelAlternatingPorts.nonadjacent m i chosenI j chosenJ
  by_cases atZero : i = 0
  · subst i
    exact zero_edges R C two j adjacent
  by_cases otherZero : j = 0
  · subst j
    exact (zero_edges R C two i adjacent.symm).symm
  exact positive_edges R C lower upper i j atZero otherZero chosenI chosenJ adjacent

end
end FourColor.DiskBoundaryAlternatingException
