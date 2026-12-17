import Mettapedia.Combinatorics.WitnessRigidity.CornerProjection
import Mettapedia.Combinatorics.WitnessRigidity.BlockReadings

/-!
# Affine inequations have a corner at every hole

At a zero of a form each active bit has a nonzero increment. Two
increments with nonzero sum give the three accepted points directly.
If there is no such pair, every accepted point changes exactly one
active bit. That gives a separating affine equation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {S Y : Finset ι} {f g : Finset ι → F}

omit [DecidableEq ι] in
theorem single_increment (t : ι → F) (live : ∑ i, t i ≠ 0)
    (pair : ∀ i j, i ≠ j → t i ≠ 0 → t j ≠ 0 → t i + t j = 0) :
    ∑ i, t i * t i = 1 := by
  classical
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero live
  have rest (j) (ne : j ≠ i) : t j = 0 := by
    by_contra hj
    have e := pair i j ne.symm hi hj
    apply live
    rw [← add_sum_erase _ _ (mem_univ i),sum_eq_single j]
    · exact e
    · intro k hk diff
      by_contra nk
      have f := pair i k (mem_erase.mp hk).1.symm hi nk
      have g := pair j k diff.symm hj nk
      have h : t i = t j := add_right_cancel (f.trans g.symm)
      rw [← h,twice] at e
      exact hi (neg_eq_zero.mp e)
    simp [ne]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by rw [rest j ne,zero_mul])]
  exact Spin.sq hi

theorem affine_corner (lin : LinearForm L) (hx : Hull (fun y => L y ≠ 0) x)
    (zero : L x = 0) : AtPoint (fun y => L y ≠ 0) x := by
  obtain ⟨e,t,g⟩ := affine_signs lin
  let δ (i) := spin i x * t i
  have change (i) : L (Spin.turn i x) = δ i := by
    rw [g,linear_turn,← add_assoc,← g,zero,zero_add]
  by_cases pair : ∃ i j, i ≠ j ∧ δ i ≠ 0 ∧ δ j ≠ 0 ∧ δ i + δ j ≠ 0
  · obtain ⟨i,j,ne,a,b,c⟩ := pair
    refine ⟨fun h => h zero,Spin.turn i x,Spin.turn j x,Spin.turn i (Spin.turn j x),by dsimp only; rwa [change],
      by dsimp only; rwa [change],?_,?_⟩
    · dsimp only
      rw [g,linear_turn,spin_other ne,← add_assoc,← g,change,add_comm]
      exact c
    intro k
    by_cases ki : k = i
    · subst k
      rw [spin_turn,spin_turn,spin_other ne]
      ring
    rw [spin_other ki,spin_other ki]
    ring
  let v (i) (y) := (spin i y - spin i x) * t i
  have val (y) : ∑ i, v i y = L y := by
    rw [← sub_zero (L y),← zero,g,g,add_sub_add_left_eq_sub,linear,linear,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul ..)
  have nz (i y) (h : v i y ≠ 0) : v i y = δ i := by
    rcases slope_sign _ _ (spin_ne i y) (spin_ne i x) with u|u
    · simp [v,u] at h
    simp [v,δ,u,sub_eq_add_neg,← neg_add,twice]
  have sums (y) (hy : L y ≠ 0) : ∑ i, v i y * δ i = 1 := by
    have p : ∀ i j, i ≠ j → v i y ≠ 0 → v j y ≠ 0 → v i y + v j y = 0 := by
      intro i j ne a b
      rw [nz i y a,nz j y b]
      exact by_contra fun s => pair ⟨i,j,ne,nz i y a ▸ a,nz j y b ▸ b,s⟩
    rw [← single_increment (fun i => v i y) (by rwa [val]) p]
    exact sum_congr rfl fun i _ => by
      by_cases h : v i y = 0
      · simp [h]
      rw [nz i y h]
  have lin' := (LinearForm.sum (U := univ) (u := fun i y => v i y * δ i)
    (fun i _ => (((spin_linear i).sub (LinearForm.const _)).mul_right _).mul_right _)).sub
      (LinearForm.const 1)
  have z := hx _ lin' (fun y hy => sub_eq_zero.mpr (sums y hy))
  simp [v] at z

theorem linear_stable (h : DegreeLE f 1) : Stable fun x => f x ≠ 0 := by
  intro x hx b
  have lin := Observation.power_one.mp (Observation.power_id.mpr h)
  exact ⟨x,affine_corner lin hx (not_not.mp b),Survives.refl⟩

theorem strict_stable (h : Vanishes f m) (pos : 0 < weight f) (lt : 2 * weight f < 3 * 2^m) :
    Stable fun x => f x ≠ 0 := by
  obtain ⟨_,a,g⟩ := small_projection h pos lt
  exact of_projection a (linear_stable g)

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
