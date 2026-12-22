import Mettapedia.Combinatorics.WitnessRigidity.TrioLower
import Mettapedia.Combinatorics.WitnessRigidity.TrioMoment

/-!
# A single nonvanishing evaluation restores the full bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

def bonus (f : Point 2 → Y) (a x : Point 2) := share f x / 3 + 2/9 + if x = a then 4/9 else 0

theorem bonus_sum (size : #(univ.image f) = 7) (a : Point 2) :
    ∑ x, bonus f a x = 43/9 := by
  simp only [bonus,sum_add_distrib,div_eq_mul_inv,← sum_mul,Mass.mass,
    size,sum_const,nsmul_eq_mul,points,sum_ite_eq',mem_univ,ite_true]
  norm_num

theorem evaluation (size : #(univ.image f) = 7) {p : Test 2}
    {a : Point 2} (u : share f a = 1) (v : eval a p ≠ 0) :
    ∀ x, bonus f a x - 2/9 * (ord p x : ℚ) ≤ share f x * score p x := by
  intro x
  by_cases h : x = a
  · subst x
    rw [score_eval v]
    simp only [bonus,ite_true,u]
    linarith [show (0:ℚ) ≤ ord p a by positivity]
  have w := tangent (ord p x) 0 (m := share f x) (t := 2/9) (c := share f x/3+2/9)
    (share_pos _ _).le (by linarith [share_max f x]) (by linarith [low size x])
    (by linarith [low size x]) le_rfl
  simpa [bonus,h,pay,score] using w

theorem recover (size : #(univ.image f) = 7) {p : Test 2} (z : p ≠ 0)
    (e : p.totalDegree = 2) {a : Point 2} (u : share f a = 1) (v : eval a p ≠ 0) :
    7 * rate p.totalDegree ≤ ∑ x, share f x * score p x := by
  have q := sum_le_sum (s := univ) (fun x _ => evaluation size u v x)
  rw [sum_sub_distrib,← mul_sum,bonus_sum size] at q
  have t := total_order z
  rw [e] at t
  have r : ∑ x, (ord p x:ℚ) ≤ 6 := by exact_mod_cast (show ∑ x, ord p x ≤ 6 by omega)
  rw [e]
  norm_num [rate]
  linarith only [q,r]

theorem triangle (size : #(univ.image f) = 7) (h : ¬Flat f) : Exact f 7 := by
  refine ⟨?_,by simpa [size] using Bound.count f⟩
  by_cases q : ∃ y, #(cell f y) = 3
  · obtain ⟨y,d⟩ := q
    refine ⟨share f,fun _ => (share_pos _ _).le,exhaust f,?_⟩
    intro p z
    by_cases e : p.totalDegree = 2
    · have r : ∃ x ∉ cell f y, eval x p ≠ 0 := by
        by_contra! r
        exact h ⟨y,d,support_three z e.le d r⟩
      obtain ⟨x,b,c⟩ := r
      exact recover size z e (outside size d (fun w => b (in_cell.mpr w))) c
    exact relaxed size le_rfl z (fun a => (e a).elim)
  push Not at q
  have r := Secant.sharp f (h := 1) (by decide) (fun x => by
    have b := small size (f x)
    have c := q (f x)
    have t : 0 < #(cell f (f x)) := hits.mpr (mem_image_of_mem f (mem_univ _))
    omega)
  simpa [size] using r

end Mettapedia.Combinatorics.WitnessRigidity.Trio
