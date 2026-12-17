import Mettapedia.Combinatorics.WitnessRigidity.ClashConsequences

/-!
# Full-rank homogeneous directions and the affine case
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

theorem homogeneous [Fintype I] [Nonempty I] (p : Quadratic P)
    (d : Input I) (inj : Function.Injective (fun y => polar P d (rise y))) :
    3^Fintype.card I < (P '' legal I).ncard ^ 2 := by
  obtain ⟨x,a,c⟩ := endpoints d.1
  let base : Input I := (x,0)
  apply distinct (fun y => base+rise y+d) (fun y => base+rise y-d)
  · intro y
    exact signs_valid (by simpa [base,rise,add_comm] using a) _
  · intro y
    have e : Signs (x-d.1) := by
      intro i v
      exact c i (sub_eq_zero.mpr (sub_eq_zero.mp v).symm)
    exact signs_valid (by simpa [base,rise] using e) _
  intro y w h
  simp only [Energy.difference p,LinearMap.neg_apply,map_add,add_right_inj,
    neg_inj,Quadratic.lin_apply] at h
  exact inj h

theorem affine_regular (p : Quadratic P) (s : Agrees P)
    (l : ∀ a b, polar P (rise a) (rise b) = 0) : Regular P 0 0 := by
  let f := relative P 0 0
  have e (a b) : f (a+b) = f a + f b := by
    have u := sum_value (q := f) (by simp [f,relative]) a b
    simpa only [f,relative_polar p,l,add_zero] using u
  have t (a) : f a - f (-a) = -f a := by
    have v : f (-a) = -f a := eq_neg_of_add_eq_zero_left
      (by rw [← e,neg_add_cancel]; simp [f,relative])
    rw [v,sub_neg_eq_add,twice]
  intro a b h
  have v : f a - f (-a) = f b - f (-b) := by
    simp only [f,relative,sub_sub_sub_cancel_right]
    simpa only [sub_eq_add_neg] using h
  rw [t,t,neg_inj] at v
  have k : f (a-b) = 0 := by
    rw [sub_eq_add_neg,e,v,← e,add_neg_cancel]
    simp [f,relative]
  simp only [f,relative,zero_add,sub_eq_zero] at k
  have d := s (0,0) (0,a-b) rfl k.symm (by simp [Valid])
  exact sub_eq_zero.mp (funext fun i => d i rfl)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
