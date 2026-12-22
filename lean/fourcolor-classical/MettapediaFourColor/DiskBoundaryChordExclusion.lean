import MettapediaFourColor.IndexedTriangularDisk
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chord exclusion at a triangular disk boundary of degree three or four

An actual indexed outer facial circuit supplies its two boundary darts at
each vertex. A chord occupies the first or last interior star position.
Triangular closure then gives a shorter chord, or forces two consecutive
outer edges to bound an inner triangle. The latter closes a star of size
two, contradicting the boundary minimum. Descent is on the index interval.
-/
namespace FourColor.DiskBoundaryChordExclusion

open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType TriangularDiskDouble IndexedTriangularDisk EulerianSphere
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def step (n : ℕ) : Perm (Fin (n + 3)) := Equiv.addRight 1

variable {n : ℕ} (C : Cap R (step n))

def edge (i : Fin (n + 3)) : R.D := R.alpha (C.seamDart (i - 1)).val
def finish (i : Fin (n + 3)) : R.D := R.alpha (edge R C (i + 1))

theorem edge_source (i : Fin (n + 3)) : R.vertOf (edge R C i) = C.port i := by
  rw [edge,C.target_seam]
  simp [step]

theorem edge_target (i : Fin (n + 3)) :
    R.vertOf (R.alpha (edge R C i)) = C.port (i - 1) := by
  rw [edge,R.alpha_involutive,C.source_seam]

theorem finish_source (i : Fin (n + 3)) : R.vertOf (finish R C i) = C.port i := by
  rw [finish,edge_target,add_sub_cancel_right]

theorem finish_target (i : Fin (n + 3)) :
    R.vertOf (R.alpha (finish R C i)) = C.port (i + 1) := by
  rw [finish,R.alpha_involutive,edge_source]

theorem edge_outer (i : Fin (n + 3)) : dartOrbitFace R (edge R C i) = outer R :=
  C.seamDart_exposed (i - 1)

theorem forward (i : Fin (n + 3)) : R.rho (finish R C i) = edge R C i := by
  have face : R.phi (edge R C (i + 1)) = edge R C i := by
    have same : (⟨R.phi (edge R C (i + 1)),
        (dartOrbitFace_phi_eq R _).trans (edge_outer R C _)⟩ : OuterDart R) =
        ⟨edge R C i,edge_outer R C i⟩ := by
      apply C.geometry.outer_simple
      change R.vertOf (R.phi (edge R C (i + 1))) = R.vertOf (edge R C i)
      rw [R.vert_phi_eq_vert_alpha,edge_target,edge_source,add_sub_cancel_right]
    exact congrArg Subtype.val same
  exact face

include C in
private theorem star (v : V) : R.rho.IsCycleOn (R.dartsAt v) := by
  refine ⟨⟨?_,R.rho.injective.injOn,?_⟩,?_⟩
  · intro d member
    change d ∈ R.dartsAt v at member
    change R.rho d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,R.vert_rho]
      using member
  · intro d member
    change d ∈ R.dartsAt v at member
    refine ⟨R.rho.symm d,?_,R.rho.apply_symm_apply d⟩
    have equal := R.vert_rho (R.rho.symm d)
    rw [R.rho.apply_symm_apply] at equal
    change R.rho.symm d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,← equal]
      using member
  · intro d hd e he
    apply C.geometry.cyclic
    change d ∈ R.dartsAt v at hd
    change e ∈ R.dartsAt v at he
    have left : R.vertOf d = v := by simpa [RotationSystem.dartsAt] using hd
    have right : R.vertOf e = v := by simpa [RotationSystem.dartsAt] using he
    exact left.trans right.symm

theorem cube_reverse (i : Fin (n + 3)) :
    R.phi (R.phi (R.phi (R.alpha (edge R C i)))) = R.alpha (edge R C i) := by
  let d := R.alpha (edge R C i)
  have inner : dartOrbitFace R d ≠ outer R := by
    simpa only [d,edge,R.alpha_involutive] using (C.seamDart (i - 1)).property
  have count := C.geometry.triangles (dartOrbitFace R d) inner
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  have period := (faceOrbit_isCycleOn R d).pow_card_apply (R.mem_faceOrbit_self d)
  rw [count] at period
  simpa only [pow_succ,pow_zero,Perm.one_apply,Perm.mul_apply] using period

variable (lower : ∀ i, 3 ≤ degree R (C.port i))
  (upper : ∀ i, degree R (C.port i) ≤ 4)

include lower in
private theorem no_short_return (i : Fin (n + 3)) (k : ℕ) (positive : 0 < k)
    (short : k < 3) : (R.rho ^ k) (edge R C i) ≠ edge R C i := by
  intro returned
  have cycle := star R C (C.port i)
  have divides := (cycle.pow_apply_eq (by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,edge_source])).mp
    returned
  have small := Nat.le_of_dvd positive divides
  have high := lower i
  change degree R (C.port i) ≤ k at small
  omega

include lower in
theorem interior_gap (i : Fin (n + 3)) : R.rho (edge R C i) ≠ finish R C i := by
  intro same
  apply no_short_return R C lower i 2 (by decide) (by decide)
  change R.rho (R.rho (edge R C i)) = edge R C i
  rw [same,forward]

include upper in
theorem interior_position (i : Fin (n + 3)) (d : R.D) (source : R.vertOf d = C.port i)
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
  have size : s.card ≤ 4 := upper i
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

theorem first_back (i : Fin (n + 3)) (d : R.D) (first : R.rho (edge R C i) = d) :
    R.phi (R.phi d) = R.alpha (edge R C i) := by
  have start : R.phi (R.alpha (edge R C i)) = d := by
    change R.rho (R.alpha (R.alpha (edge R C i))) = d
    rwa [R.alpha_involutive]
  have cube := cube_reverse R C i
  rwa [start] at cube

include lower in
theorem mixed_impossible (i j : Fin (n + 3)) (d : R.D)
    (first : R.rho (edge R C i) = d)
    (last : R.rho (R.alpha d) = finish R C j) : False := by
  have close := first_back R C i d first
  have face : R.phi d = finish R C j := last
  rw [face] at close
  have turn : R.rho (edge R C (j + 1)) = R.alpha (edge R C i) := by
    simpa only [finish,RotationSystem.phi_apply,R.alpha_involutive] using close
  have equal := congrArg R.vertOf turn
  rw [R.vert_rho,edge_source,edge_target] at equal
  have indices : j + 1 = i - 1 := C.port.injective equal
  have index : i = (j + 1) + 1 := (sub_eq_iff_eq_add.mp indices.symm)
  apply interior_gap R C lower (j + 1)
  change R.rho (edge R C (j + 1)) = R.alpha (edge R C ((j + 1) + 1))
  rwa [← index]

theorem last_child_target (i : Fin (n + 3)) (d : R.D)
    (last : R.rho d = finish R C i) :
    R.vertOf (R.alpha (R.rho (edge R C (i + 1)))) = R.vertOf (R.alpha d) := by
  have preceding : R.phi (R.alpha d) = finish R C i := by
    change R.rho (R.alpha (R.alpha d)) = _
    rwa [R.alpha_involutive]
  have close : R.phi (R.phi (finish R C i)) = R.alpha d := by
    apply R.phi.injective
    have cube := cube_reverse R C (i + 1)
    change R.phi (R.phi (R.phi (finish R C i))) = _ at cube
    rw [cube,preceding]
    rfl
  have face : R.phi (finish R C i) = R.rho (edge R C (i + 1)) := by
    simp only [finish,RotationSystem.phi_apply,R.alpha_involutive]
  rw [face] at close
  have equal := congrArg R.vertOf close
  rwa [R.vert_phi_eq_vert_alpha] at equal

include lower upper in
theorem boundary_edges (i j : Fin (n + 3)) (d : R.D)
    (source : R.vertOf d = C.port i) (target : R.vertOf (R.alpha d) = C.port j) :
    j = i - 1 ∨ j = i + 1 := by
  have ordered : ∀ k : ℕ, ∀ i j : Fin (n + 3), ∀ d : R.D,
      i.val + k = j.val → R.vertOf d = C.port i →
      R.vertOf (R.alpha d) = C.port j → d = edge R C i ∨ d = finish R C i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i j d distance source target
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
        have small := ih (k - 1) (by omega) next j q (by dsimp [next]; omega) qSource qTarget
        rcases small with same | same
        · apply no_short_return R C lower (i + 1) 1 (by decide) (by decide)
          simpa only [q,atNext,pow_one] using same
        · exact interior_gap R C lower (i + 1) (by simpa only [q,atNext] using same)
      rcases interior_position R C upper i d source atEdge atFinish with first | last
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
        rcases interior_position R C upper j (R.alpha d) target reverseEdge reverseFinish
          with otherFirst | otherLast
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
              intro h
              have zero : j.val = 0 := congrArg Fin.val h
              omega)]
          have small := ih (k - 1) (by omega) i previous (R.rho d)
            (by dsimp [previous]; omega) (by rwa [R.vert_rho])
            (by simpa only [atPrevious] using qTarget)
          rcases small with same | same
          · apply False.elim
            apply no_short_return R C lower i 2 (by decide) (by decide)
            change R.rho (R.rho (edge R C i)) = edge R C i
            rwa [first]
          · exact False.elim (lastImpossible same)
        · exact False.elim (mixed_impossible R C lower i j d first otherLast)
      · exact False.elim (lastImpossible last)
  rcases le_total i.val j.val with forward | backward
  · rcases ordered (j.val - i.val) i j d (by omega) source target with same | same
    · rw [same,edge_target] at target
      exact Or.inl (C.port.injective target.symm)
    · rw [same,finish_target] at target
      exact Or.inr (C.port.injective target.symm)
  · rcases ordered (i.val - j.val) j i (R.alpha d) (by omega) target
      (by rwa [R.alpha_involutive]) with same | same
    · have back : R.vertOf (R.alpha (R.alpha d)) = C.port i := by
        rwa [R.alpha_involutive]
      rw [same,edge_target] at back
      have equal := C.port.injective back
      exact Or.inr (sub_eq_iff_eq_add.mp equal)
    · have back : R.vertOf (R.alpha (R.alpha d)) = C.port i := by
        rwa [R.alpha_involutive]
      rw [same,finish_target] at back
      have equal := C.port.injective back
      exact Or.inl (eq_sub_iff_add_eq.mpr equal)

include lower upper in
theorem boundary_adj (i j : Fin (n + 3)) :
    (rotationPrimalGraph R).Adj (C.port i) (C.port j) ↔ (cycleGraph (n + 3)).Adj i j := by
  constructor
  · rintro ⟨d,source,target⟩
    rcases boundary_edges R C lower upper i j d source target with previous | next
    · apply cycleGraph_adj.mpr
      left
      apply sub_eq_iff_eq_add.mpr
      have equal := eq_sub_iff_add_eq.mp previous
      simpa only [add_comm] using equal.symm
    · apply cycleGraph_adj.mpr
      right
      apply sub_eq_iff_eq_add.mpr
      simpa only [add_comm] using next
  · intro adjacent
    rcases cycleGraph_adj.mp adjacent with previous | next
    · have equal := sub_eq_iff_eq_add.mp previous
      have indices : i - 1 = j := by rw [equal]; simp [add_comm]
      exact ⟨edge R C i,edge_source R C i,by rw [edge_target,indices]⟩
    · have equal := sub_eq_iff_eq_add.mp next
      exact ⟨finish R C i,finish_source R C i,by
        rw [finish_target,equal]
        exact congrArg C.port (add_comm i 1)⟩

include lower upper in
def boundaryEmbedding : cycleGraph (n + 3) ↪g rotationPrimalGraph R where
  toEmbedding := C.port
  map_rel_iff' := fun {i j} => boundary_adj R C lower upper i j

end
end FourColor.DiskBoundaryChordExclusion
