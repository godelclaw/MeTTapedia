import MettapediaFourColor.DiskBoundaryChordExclusion

/-!
# Chord exclusion on a boundary interval with bounded degrees

The boundary descent needs the upper degree bound only on its index
interval. In particular, one exceptional vertex at index zero does not
invalidate chord exclusion between the other boundary vertices.
-/
namespace FourColor.DiskBoundaryChordInterval

open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType TriangularDiskDouble IndexedTriangularDisk EulerianSphere
open DiskBoundaryChordExclusion
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) {n : ℕ} (C : Cap R (step n))

include C in
theorem star (v : V) : R.rho.IsCycleOn (R.dartsAt v) := by
  refine ⟨⟨?_,R.rho.injective.injOn,?_⟩,?_⟩
  · intro d member
    change d ∈ R.dartsAt v at member
    change R.rho d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,R.vert_rho]
      using member
  · intro d member
    change d ∈ R.dartsAt v at member
    refine ⟨R.rho.symm d,?_,R.rho.apply_symm_apply d⟩
    have same := R.vert_rho (R.rho.symm d)
    rw [R.rho.apply_symm_apply] at same
    change R.rho.symm d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,← same]
      using member
  · intro d hd e he
    apply C.geometry.cyclic
    have left : R.vertOf d = v := by simpa [RotationSystem.dartsAt] using hd
    have right : R.vertOf e = v := by simpa [RotationSystem.dartsAt] using he
    exact left.trans right.symm

theorem short_return (lower : ∀ i, 3 ≤ degree R (C.port i))
    (i : Fin (n + 3)) (k : ℕ) (positive : 0 < k) (short : k < 3) :
    (R.rho ^ k) (edge R C i) ≠ edge R C i := by
  intro returned
  have cycle := star R C (C.port i)
  have divides := (cycle.pow_apply_eq (by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,
      edge_source])).mp returned
  have small := Nat.le_of_dvd positive divides
  have high := lower i
  change degree R (C.port i) ≤ k at small
  omega

theorem interior_position_at (i : Fin (n + 3)) (upper : degree R (C.port i) ≤ 4)
    (d : R.D) (source : R.vertOf d = C.port i)
    (notEdge : d ≠ edge R C i) (notFinish : d ≠ finish R C i) :
    R.rho (edge R C i) = d ∨ R.rho d = finish R C i := by
  let s := R.dartsAt (C.port i)
  have cycle := star R C (C.port i)
  have startMember : edge R C i ∈ R.dartsAt (C.port i) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,edge_source]
  have endMember : d ∈ R.dartsAt (C.port i) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,source]
  obtain ⟨k,bound,last⟩ := cycle.exists_pow_eq startMember endMember
  have period := cycle.pow_card_apply startMember
  have size : s.card ≤ 4 := upper
  have zero : k ≠ 0 := by
    intro h
    exact notEdge (by simpa only [h,pow_zero,Perm.one_apply] using last.symm)
  by_cases one : k = 1
  · exact Or.inl (by simpa only [one,pow_one] using last)
  have notLast : k + 1 ≠ s.card := by
    intro h
    apply notFinish
    apply R.rho.injective
    rw [forward,← last,← Perm.mul_apply,← pow_succ']
    simpa only [h] using period
  have two : k = 2 := by change k < s.card at bound; omega
  have four : s.card = 4 := by change k < s.card at bound; omega
  apply Or.inr
  apply R.rho.injective
  rw [forward]
  change (R.rho ^ 2) d = edge R C i
  rw [← last,← Perm.mul_apply,← pow_add]
  have exponent : 2 + k = (R.dartsAt (C.port i)).card := by
    change 2 + k = s.card
    omega
  rw [exponent]
  exact period

variable (lower : ∀ i, 3 ≤ degree R (C.port i))
  (upper : ∀ i, i ≠ 0 → degree R (C.port i) ≤ 4)

include lower upper in
theorem ordered (k : ℕ) (i j : Fin (n + 3)) (d : R.D)
    (positive : 1 ≤ i.val) (distance : i.val + k = j.val)
    (source : R.vertOf d = C.port i) (target : R.vertOf (R.alpha d) = C.port j) :
    d = edge R C i ∨ d = finish R C i := by
  induction k using Nat.strong_induction_on generalizing i j d with
  | _ k ih =>
    by_cases atEdge : d = edge R C i
    · exact Or.inl atEdge
    by_cases atFinish : d = finish R C i
    · exact Or.inr atFinish
    have nonzero : 0 < k := by
      by_contra small
      have indices : i = j := Fin.ext (by omega)
      exact R.no_self_loops d (source.trans (indices ▸ target.symm))
    have nextIndex : (⟨i.val + 1,by have := j.isLt; omega⟩ : Fin (n + 3)) = i + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one]
      rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    have lastImpossible (last : R.rho d = finish R C i) : False := by
      let next : Fin (n + 3) := ⟨i.val + 1,by have := j.isLt; omega⟩
      have atNext : next = i + 1 := nextIndex
      let q := R.rho (edge R C (i + 1))
      have qSource : R.vertOf q = C.port next := by
        dsimp [q]
        rw [R.vert_rho,edge_source,atNext]
      have qTarget : R.vertOf (R.alpha q) = C.port j :=
        (last_child_target R C i d last).trans target
      have small := ih (k - 1) (by omega) next j q (by dsimp [next]; omega)
        (by dsimp [next]; omega) qSource qTarget
      rcases small with same | same
      · apply short_return R C lower (i + 1) 1 (by decide) (by decide)
        simpa only [q,atNext,pow_one] using same
      · exact interior_gap R C lower (i + 1) (by simpa only [q,atNext] using same)
    have awayI : i ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega
    have awayJ : j ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega
    rcases interior_position_at R C i (upper i awayI) d source atEdge atFinish with first | last
    · have reverseEdge : R.alpha d ≠ edge R C j := by
        intro same
        have equal := congrArg (fun a => R.vertOf (R.alpha a)) same
        rw [R.alpha_involutive,source,edge_target] at equal
        have indices : i = j - 1 := C.port.injective equal
        have next : j = i + 1 := (sub_eq_iff_eq_add.mp indices.symm)
        apply atFinish
        apply R.alpha.injective
        simpa only [finish,R.alpha_involutive,next] using same
      have reverseFinish : R.alpha d ≠ finish R C j := by
        intro same
        have equal := congrArg (fun a => R.vertOf (R.alpha a)) same
        rw [R.alpha_involutive,source,finish_target] at equal
        have indices : i = j + 1 := C.port.injective equal
        apply atEdge
        apply R.alpha.injective
        simpa only [finish,indices] using same
      rcases interior_position_at R C j (upper j awayJ) (R.alpha d) target
          reverseEdge reverseFinish with otherFirst | otherLast
      · have back := first_back R C j (R.alpha d) otherFirst
        have qFace : R.phi (R.rho d) = R.alpha (edge R C j) := by
          simpa only [RotationSystem.phi_apply,R.alpha_involutive] using back
        have qTarget := congrArg R.vertOf qFace
        rw [R.vert_phi_eq_vert_alpha,edge_target] at qTarget
        let previous : Fin (n + 3) := ⟨j.val - 1,by omega⟩
        have atPrevious : previous = j - 1 := by
          apply Fin.ext
          change j.val - 1 = (j - 1).val
          rw [Fin.val_sub_one_of_ne_zero awayJ]
        have small := ih (k - 1) (by omega) i previous (R.rho d) positive
          (by dsimp [previous]; omega) (by rwa [R.vert_rho])
          (by simpa only [atPrevious] using qTarget)
        rcases small with same | same
        · apply False.elim
          apply short_return R C lower i 2 (by decide) (by decide)
          change R.rho (R.rho (edge R C i)) = edge R C i
          rwa [first]
        · exact False.elim (lastImpossible same)
      · exact False.elim (mixed_impossible R C lower i j d first otherLast)
    · exact False.elim (lastImpossible last)

include lower upper in
theorem boundary_edges (i j : Fin (n + 3)) (awayI : i ≠ 0) (awayJ : j ≠ 0)
    (d : R.D) (source : R.vertOf d = C.port i) (target : R.vertOf (R.alpha d) = C.port j) :
    j = i - 1 ∨ j = i + 1 := by
  have positiveI : 1 ≤ i.val := by
    by_contra small
    exact awayI (Fin.ext (by simp only [Fin.val_zero]; omega))
  have positiveJ : 1 ≤ j.val := by
    by_contra small
    exact awayJ (Fin.ext (by simp only [Fin.val_zero]; omega))
  rcases le_total i.val j.val with forward | backward
  · rcases ordered R C lower upper (j.val - i.val) i j d positiveI (by omega) source target
        with same | same
    · rw [same,edge_target] at target
      exact Or.inl (C.port.injective target.symm)
    · rw [same,finish_target] at target
      exact Or.inr (C.port.injective target.symm)
  · rcases ordered R C lower upper (i.val - j.val) j i (R.alpha d) positiveJ (by omega)
        target (by rwa [R.alpha_involutive]) with same | same
    · have back : R.vertOf (R.alpha (R.alpha d)) = C.port i := by rwa [R.alpha_involutive]
      rw [same,edge_target] at back
      exact Or.inr (sub_eq_iff_eq_add.mp (C.port.injective back))
    · have back : R.vertOf (R.alpha (R.alpha d)) = C.port i := by rwa [R.alpha_involutive]
      rw [same,finish_target] at back
      exact Or.inl (eq_sub_iff_add_eq.mpr (C.port.injective back))

end
end FourColor.DiskBoundaryChordInterval
