import MettapediaFourColor.DiskBoundaryChordInterval
import MettapediaFourColor.NativeSimpleCore

/-!
# One boundary exception of degree five cannot supply a chord

All other boundary stars have degree three or four. Interval descent
first excludes chords between those ordinary boundary vertices. The
first and last interior darts at the exceptional star cannot end on the
boundary. A remaining boundary chord would occupy its unique middle
position; the ordinary opposite star then forces another boundary dart
in one of the excluded positions.
-/
namespace FourColor.SingleDefectDiskChords

open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType TriangularDiskDouble IndexedTriangularDisk EulerianSphere
open DiskBoundaryChordExclusion
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) {n : ℕ} (C : Cap R (step n))
  (simple : NativeSimpleCore.Simple R)
  (lower : ∀ i, 3 ≤ degree R (C.port i))
  (upper : ∀ i, i ≠ 0 → degree R (C.port i) ≤ 4)

private theorem one_ne_zero : (1 : Fin (n + 3)) ≠ 0 := by
  intro same
  have value := congrArg Fin.val same
  simp only [Fin.val_one,Fin.val_zero] at value
  omega

private theorem previous_ne_zero : (-1 : Fin (n + 3)) ≠ 0 := by
  intro same
  exact one_ne_zero (n := n) (neg_eq_zero.mp same)

include simple lower upper in
theorem first_not_boundary (j : Fin (n + 3)) :
    R.vertOf (R.alpha (R.rho (edge R C 0))) ≠ C.port j := by
  intro target
  let d := R.rho (edge R C 0)
  have source : R.vertOf d = C.port 0 := (R.vert_rho _).trans (edge_source R C 0)
  have away : j ≠ 0 := by
    intro same
    apply R.no_self_loops d
    exact source.trans (target.trans (congrArg C.port same)).symm
  have back := first_back R C 0 d rfl
  have qSource : R.vertOf (R.phi d) = C.port j :=
    (R.vert_phi_eq_vert_alpha d).trans target
  have qTarget : R.vertOf (R.alpha (R.phi d)) = C.port (-1) :=
    (R.vert_phi_eq_vert_alpha (R.phi d)).symm.trans
      ((congrArg R.vertOf back).trans (edge_target R C 0))
  rcases DiskBoundaryChordInterval.boundary_edges R C lower upper j (-1) away
      (previous_ne_zero (n := n)) (R.phi d) qSource qTarget with previous | next
  · have zero : j = 0 := by
      have same := eq_sub_iff_add_eq.mp previous
      simpa only [neg_add_cancel] using same.symm
    exact away zero
  · have last : R.rho (R.alpha d) = finish R C j := by
      apply simple
      · exact qSource.trans (finish_source R C j).symm
      · exact qTarget.trans ((congrArg C.port next).trans (finish_target R C j).symm)
    exact mixed_impossible R C lower 0 j d rfl last

include simple lower upper in
theorem last_not_boundary (d : R.D) (source : R.vertOf d = C.port 0)
    (last : R.rho d = finish R C 0) (j : Fin (n + 3)) :
    R.vertOf (R.alpha d) ≠ C.port j := by
  intro target
  have away : j ≠ 0 := by
    intro same
    apply R.no_self_loops d
    exact source.trans (target.trans (congrArg C.port same)).symm
  let q := R.rho (edge R C 1)
  have qSource : R.vertOf q = C.port 1 := (R.vert_rho _).trans (edge_source R C 1)
  have qTarget : R.vertOf (R.alpha q) = C.port j := by
    have same := last_child_target R C 0 d last
    simpa only [zero_add] using same.trans target
  rcases DiskBoundaryChordInterval.boundary_edges R C lower upper 1 j
      (one_ne_zero (n := n)) away q qSource qTarget with previous | next
  · exact away (by simpa only [sub_self] using previous)
  · have equal : q = finish R C 1 := by
      apply simple
      · exact qSource.trans (finish_source R C 1).symm
      · exact qTarget.trans ((congrArg C.port next).trans (finish_target R C 1).symm)
    exact interior_gap R C lower 1 equal

include C in
theorem last_of_power (d : R.D) (k : ℕ)
    (power : d = (R.rho ^ k) (edge R C 0))
    (count : degree R (C.port 0) = k + 2) : R.rho d = finish R C 0 := by
  have cycle := DiskBoundaryChordInterval.star R C (C.port 0)
  have startMember : edge R C 0 ∈ R.dartsAt (C.port 0) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,edge_source]
  have period := cycle.pow_card_apply startMember
  apply R.rho.injective
  rw [forward]
  change (R.rho ^ 2) d = edge R C 0
  rw [power,← Perm.mul_apply,← pow_add]
  have exponent : 2 + k = (R.dartsAt (C.port 0)).card := by
    change 2 + k = degree R (C.port 0)
    omega
  rw [exponent]
  exact period

variable (atZero : degree R (C.port 0) ≤ 5)

include simple lower upper atZero in
theorem boundary_middle (d : R.D) (source : R.vertOf d = C.port 0)
    (j : Fin (n + 3)) (target : R.vertOf (R.alpha d) = C.port j)
    (notEdge : d ≠ edge R C 0) (notFinish : d ≠ finish R C 0) :
    d = (R.rho ^ 2) (edge R C 0) ∧ 4 ≤ degree R (C.port 0) := by
  have cycle := DiskBoundaryChordInterval.star R C (C.port 0)
  have startMember : edge R C 0 ∈ R.dartsAt (C.port 0) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,edge_source]
  have endMember : d ∈ R.dartsAt (C.port 0) := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,source]
  obtain ⟨k,bound,last⟩ := cycle.exists_pow_eq startMember endMember
  have period := cycle.pow_card_apply startMember
  have zero : k ≠ 0 := by
    intro same
    exact notEdge (by simpa only [same,pow_zero,Perm.one_apply] using last.symm)
  have notLast : k + 1 ≠ (R.dartsAt (C.port 0)).card := by
    intro same
    apply notFinish
    apply R.rho.injective
    rw [forward,← last,← Perm.mul_apply,← pow_succ']
    simpa only [same] using period
  have one : k ≠ 1 := by
    intro same
    have first : d = R.rho (edge R C 0) := by simpa only [same,pow_one] using last.symm
    exact first_not_boundary R C simple lower upper j (first ▸ target)
  change k < degree R (C.port 0) at bound
  change k + 1 ≠ degree R (C.port 0) at notLast
  have choices : k = 2 ∨ k = 3 := by omega
  rcases choices with two | three
  · exact ⟨by simpa only [two] using last.symm,by omega⟩
  · have count : degree R (C.port 0) = k + 2 := by omega
    exact (last_not_boundary R C simple lower upper d source
      (last_of_power R C d k last.symm count) j target).elim

include simple lower upper atZero in
theorem zero_boundary_edges (j : Fin (n + 3)) (d : R.D)
    (source : R.vertOf d = C.port 0) (target : R.vertOf (R.alpha d) = C.port j) :
    j = -1 ∨ j = 1 := by
  by_cases atEdge : d = edge R C 0
  · left
    rw [atEdge,edge_target] at target
    exact C.port.injective target.symm
  by_cases atFinish : d = finish R C 0
  · right
    rw [atFinish,finish_target] at target
    exact C.port.injective target.symm
  obtain ⟨middle,four⟩ := boundary_middle R C simple lower upper atZero
    d source j target atEdge atFinish
  have away : j ≠ 0 := by
    intro same
    apply R.no_self_loops d
    exact source.trans (target.trans (congrArg C.port same)).symm
  have reverseEdge : R.alpha d ≠ edge R C j := by
    intro same
    have equal := congrArg (fun a => R.vertOf (R.alpha a)) same
    rw [R.alpha_involutive,source,edge_target] at equal
    have indices : (0 : Fin (n + 3)) = j - 1 := C.port.injective equal
    have next : j = 0 + 1 := (sub_eq_iff_eq_add.mp indices.symm)
    apply atFinish
    apply R.alpha.injective
    simpa only [finish,R.alpha_involutive,next] using same
  have reverseFinish : R.alpha d ≠ finish R C j := by
    intro same
    have equal := congrArg (fun a => R.vertOf (R.alpha a)) same
    rw [R.alpha_involutive,source,finish_target] at equal
    have indices : (0 : Fin (n + 3)) = j + 1 := C.port.injective equal
    apply atEdge
    apply R.alpha.injective
    simpa only [finish,indices] using same
  rcases DiskBoundaryChordInterval.interior_position_at R C j (upper j away) (R.alpha d)
      target reverseEdge reverseFinish with first | last
  · have back := first_back R C j (R.alpha d) first
    have qFace : R.phi (R.rho d) = R.alpha (edge R C j) := by
      simpa only [RotationSystem.phi_apply,R.alpha_involutive] using back
    have qTarget := congrArg R.vertOf qFace
    rw [R.vert_phi_eq_vert_alpha,edge_target] at qTarget
    have qSource : R.vertOf (R.rho d) = C.port 0 := (R.vert_rho d).trans source
    have choices : degree R (C.port 0) = 4 ∨ degree R (C.port 0) = 5 := by omega
    rcases choices with count | count
    · exact (last_not_boundary R C simple lower upper d source
        (last_of_power R C d 2 middle (by omega)) j target).elim
    · have power : R.rho d = (R.rho ^ 3) (edge R C 0) := by
        simpa only [pow_succ',Perm.mul_apply] using congrArg R.rho middle
      exact (last_not_boundary R C simple lower upper (R.rho d) qSource
        (last_of_power R C (R.rho d) 3 power (by omega)) (j - 1) qTarget).elim
  · have preceding : R.phi d = finish R C j := last
    let q := R.rho (edge R C (j + 1))
    have face : R.phi (finish R C j) = q := by
      simp only [q,finish,RotationSystem.phi_apply,R.alpha_involutive]
    have close : R.phi q = d := by
      apply R.phi.injective
      have cube := cube_reverse R C (j + 1)
      change R.phi (R.phi (R.phi (finish R C j))) = finish R C j at cube
      rw [face] at cube
      exact cube.trans preceding.symm
    have preTarget : R.vertOf (R.alpha (R.alpha q)) = C.port (j + 1) := by
      rw [R.alpha_involutive]
      exact (R.vert_rho _).trans (edge_source R C (j + 1))
    have first : R.alpha q = R.rho (edge R C 0) :=
      R.rho.injective (close.trans middle)
    exact (first_not_boundary R C simple lower upper (j + 1) (first ▸ preTarget)).elim

include simple lower upper atZero in
theorem boundary_edges (i j : Fin (n + 3)) (d : R.D)
    (source : R.vertOf d = C.port i) (target : R.vertOf (R.alpha d) = C.port j) :
    j = i - 1 ∨ j = i + 1 := by
  by_cases atI : i = 0
  · subst i
    simpa only [zero_sub,zero_add] using
      zero_boundary_edges R C simple lower upper atZero j d source target
  by_cases atJ : j = 0
  · subst j
    rcases zero_boundary_edges R C simple lower upper atZero i (R.alpha d) target
        (by rwa [R.alpha_involutive]) with previous | next
    · right
      simp only [previous,neg_add_cancel]
    · left
      simp only [next,sub_self]
  exact DiskBoundaryChordInterval.boundary_edges R C lower upper i j atI atJ d source target

include simple lower upper atZero in
theorem boundary_adj (i j : Fin (n + 3)) :
    (rotationPrimalGraph R).Adj (C.port i) (C.port j) ↔ (cycleGraph (n + 3)).Adj i j := by
  constructor
  · rintro ⟨d,source,target⟩
    rcases boundary_edges R C simple lower upper atZero i j d source target with previous | next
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

include simple lower in
theorem boundary_adj_at (bad : Fin (n + 3))
    (ordinary : ∀ a, a ≠ bad → degree R (C.port a) ≤ 4)
    (exception : degree R (C.port bad) ≤ 5) (i j : Fin (n + 3)) :
    (rotationPrimalGraph R).Adj (C.port i) (C.port j) ↔ (cycleGraph (n + 3)).Adj i j := by
  let e : Fin (n + 3) ≃ Fin (n + 3) := Equiv.addRight bad
  let C' := C.reindex (step n) e (by
    intro a
    change (a + 1) + bad = (a + bad) + 1
    abel)
  have lower' (a : Fin (n + 3)) : 3 ≤ degree R (C'.port a) := lower (a + bad)
  have upper' (a : Fin (n + 3)) (away : a ≠ 0) : degree R (C'.port a) ≤ 4 := by
    apply ordinary (a + bad)
    intro same
    exact away (add_right_cancel (show a + bad = 0 + bad by simpa only [zero_add] using same))
  have atZero' : degree R (C'.port 0) ≤ 5 := by
    change degree R (C.port (0 + bad)) ≤ 5
    simpa only [zero_add] using exception
  have relation := boundary_adj R C' simple lower' upper' atZero' (i - bad) (j - bad)
  change (rotationPrimalGraph R).Adj (C.port ((i - bad) + bad)) (C.port ((j - bad) + bad)) ↔
    (cycleGraph (n + 3)).Adj (i - bad) (j - bad) at relation
  have first : (i - bad) - (j - bad) = i - j := by abel
  have second : (j - bad) - (i - bad) = j - i := by abel
  simpa only [sub_add_cancel,cycleGraph_adj,first,second] using relation

end
end FourColor.SingleDefectDiskChords
