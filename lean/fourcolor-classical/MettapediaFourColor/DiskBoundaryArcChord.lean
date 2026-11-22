import MettapediaFourColor.DiskBoundaryInteriorInterval

/-!
# A chord needs a higher-degree port in each boundary arc

The interval descent from `DiskBoundaryInteriorInterval` only requires
the upper bound four on the current closed interval. Reindexing at an
endpoint of a chord forces a port of degree at least five strictly inside
the traversed cyclic arc if the endpoints have degree at most four.
-/
namespace FourColor.DiskBoundaryArcChord

open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType TriangularDiskDouble IndexedTriangularDisk EulerianSphere
open DiskBoundaryChordExclusion
open DiskBoundaryChordInterval (interior_position_at)
open DiskBoundaryInteriorInterval (short_return_at interior_gap_at mixed_impossible_at)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) {n : ℕ} (C : Cap R (step n))
  (lower : ∀ i, 3 ≤ degree R (C.port i))

include lower in
theorem ordered (k : ℕ) (i j : Fin (n + 3)) (d : R.D)
    (distance : i.val + k = j.val)
    (upper : ∀ t, i.val ≤ t.val → t.val ≤ j.val → degree R (C.port t) ≤ 4)
    (source : R.vertOf d = C.port i) (target : R.vertOf (R.alpha d) = C.port j) :
    d = edge R C i ∨ d = finish R C i := by
  induction k using Nat.strong_induction_on generalizing i j d with
  | h k ih =>
    by_cases atEdge : d = edge R C i
    · exact Or.inl atEdge
    by_cases atFinish : d = finish R C i
    · exact Or.inr atFinish
    have positive : 0 < k := by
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
        (fun t l r => upper t (by dsimp [next] at l; omega) r) qSource qTarget
      rcases small with same | same
      · apply short_return_at R C (i + 1) (lower _) 1 (by decide) (by decide)
        simpa only [q,atNext,pow_one] using same
      · exact interior_gap_at R C (i + 1) (lower _)
          (by simpa only [q,atNext] using same)
    rcases interior_position_at R C i (upper i le_rfl (by omega)) d
        source atEdge atFinish with first | last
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
      rcases interior_position_at R C j (upper j (by omega) le_rfl) (R.alpha d) target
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
          rw [Fin.val_sub_one_of_ne_zero (by
            intro zero
            have value := congrArg Fin.val zero
            simp only [Fin.val_zero] at value
            omega)]
        have small := ih (k - 1) (by omega) i previous (R.rho d)
          (by dsimp [previous]; omega)
          (fun t l r => upper t l (by dsimp [previous] at r; omega))
          (by rwa [R.vert_rho])
          (by simpa only [atPrevious] using qTarget)
        rcases small with same | same
        · apply False.elim
          apply short_return_at R C i (lower i) 2 (by decide) (by decide)
          change R.rho (R.rho (edge R C i)) = edge R C i
          rwa [first]
        · exact False.elim (lastImpossible same)
      · exact (mixed_impossible_at R C i j d (lower _) first otherLast).elim
    · exact False.elim (lastImpossible last)

include lower in
theorem high_inside (a : Fin (n + 3)) (length : ℕ)
    (positive : 1 < length) (proper : length + 1 < n + 3)
    (first : degree R (C.port a) ≤ 4)
    (last : degree R (C.port ((⟨length, by omega⟩ : Fin (n + 3)) + a)) ≤ 4)
    (chord : (rotationPrimalGraph R).Adj (C.port a)
      (C.port ((⟨length, by omega⟩ : Fin (n + 3)) + a))) :
    ∃ t : Fin (n + 3), 0 < t.val ∧ t.val < length ∧
      4 < degree R (C.port (t + a)) := by
  let e : Fin (n + 3) ≃ Fin (n + 3) := Equiv.addRight a
  let S := C.reindex (step n) e (by
    intro x
    change (x + 1) + a = (x + a) + 1
    abel)
  let b : Fin (n + 3) := ⟨length,by omega⟩
  obtain ⟨d,source,target⟩ := chord
  have low (i : Fin (n + 3)) : 3 ≤ degree R (S.port i) := lower (i + a)
  by_contra! lacks
  have bounded (i : Fin (n + 3)) (_ : (0 : Fin (n + 3)).val ≤ i.val)
      (inside : i.val ≤ b.val) : degree R (S.port i) ≤ 4 := by
    change degree R (C.port (i + a)) ≤ 4
    by_cases zero : i.val = 0
    · have index : i = 0 := Fin.ext zero
      simpa only [index,zero_add] using first
    by_cases atEnd : i.val = length
    · have index : i = b := Fin.ext atEnd
      simpa only [index] using last
    exact lacks i (by omega) (by change i.val ≤ length at inside; omega)
  have source' : R.vertOf d = S.port 0 := by
    change R.vertOf d = C.port (0 + a)
    simpa only [zero_add] using source
  have target' : R.vertOf (R.alpha d) = S.port b := target
  rcases ordered R S low length 0 b d (by simp [b]) bounded source' target' with back | next
  · rw [back,edge_target] at target'
    have index := congrArg Fin.val (S.port.injective target')
    simp only [zero_sub,Fin.coe_neg_one] at index
    change n + 2 = length at index
    omega
  · rw [next,finish_target] at target'
    have index := congrArg Fin.val (S.port.injective target')
    simp only [zero_add,Fin.val_one] at index
    change 1 = length at index
    omega

end
end FourColor.DiskBoundaryArcChord
