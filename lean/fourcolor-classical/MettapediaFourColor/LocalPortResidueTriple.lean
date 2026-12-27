import MettapediaFourColor.LocalPortResidueThird

/-!
# Counting triple collisions by translation

If the first pair agrees and the third ratio can change relative
to it, exactly one of three translates has a triple agreement.
If the triple never agrees we only need the upper bound.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

variable {l : I} {x p y : I → K} [Fintype I]

def allThree (a b c : K) := tie a b * tie a c

theorem once_more (a b c u v : K) (h : u ≠ v) :
    allThree a b c + allThree (a + u) (b + u) (c + v) +
      allThree (a - u) (b - u) (c - v) = tie a b := by
  have pos : tie (a + u) (b + u) = tie a b := by simp [tie]
  have neg : tie (a - u) (b - u) = tie a b := by simp [tie]
  rw [allThree,allThree,allThree,pos,neg,← mul_add,← mul_add,once _ _ _ _ h,mul_one]

theorem total_third (w : y ∈ W) (e : y i = 0)
    (pair : ratio p y j = ratio p y k) (h : ratio p y j ≠ ratio p y l) (a : K) :
    3 * (∑ z ∈ slice W i a, allThree (ratio p z j) (ratio p z k) (ratio p z l)) =
      ∑ z ∈ slice W i a, tie (ratio p z j) (ratio p z k) := by
  let f (z : I → K) := allThree (ratio p z j) (ratio p z k) (ratio p z l)
  have every (z : I → K) : f z + f (z + y) + f (z + -y) = tie (ratio p z j) (ratio p z k) := by
    have eq := once_more (ratio p z j) (ratio p z k) (ratio p z l) _ _ h
    change y j / p j = y k / p k at pair
    simpa only [f,ratio,Pi.add_apply,Pi.neg_apply,add_div,neg_div,sub_eq_add_neg,← pair] using eq
  have t := Finset.sum_congr (s₁ := slice W i a) rfl (fun z _ => every z)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,translate_sum w e a f,
    translate_sum (W.neg_mem w) (i := i) (by simp [e]) a f] at t
  change 3 * (∑ z ∈ slice W i a, f z) = _
  omega

theorem Block.count_third (t : Block W T) (s : Cap W T)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
    (jl : j ≠ l) (kl : k ≠ l) (m : a ≠ 0) (v : p l ≠ 0)
    (u : p j ≠ 0) :
    3 * (∑ z ∈ slice W i a, allThree (ratio p z j) (ratio p z k) (ratio p z l)) ≤
      ∑ z ∈ slice W i a, tie (ratio p z j) (ratio p z k) := by
  by_cases jk : j = k
  · subst k
    by_cases nonempty : (slice W i a).Nonempty
    · obtain ⟨x,hx⟩ := nonempty
      obtain ⟨w,h⟩ := mem_slice.mp hx
      obtain ⟨b,n,z,d⟩ := s.perturb hi hj hl jl u v w (h.trans_ne m)
      exact (total_third n z rfl d a).le
    simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  by_cases multiple : ∃ z ∈ slice W i a, ratio p z j = ratio p z k ∧ ratio p z j = ratio p z l
  · obtain ⟨x,hx,c,d⟩ := multiple
    obtain ⟨w,h⟩ := mem_slice.mp hx
    obtain ⟨b,n,z,r,e⟩ := t.third_shift s hj hk hl jk jl kl w (h.trans_ne m) v c d
    exact (total_third n z r e a).le
  have same (z) (hz : z ∈ slice W i a) :
      allThree (ratio p z j) (ratio p z k) (ratio p z l) = 0 := by
    by_cases c : ratio p z j = ratio p z k
    · have d : ratio p z j ≠ ratio p z l := fun e => multiple ⟨z,hz,c,e⟩
      simp [allThree,tie,d]
    simp [allThree,tie,c]
  rw [Finset.sum_eq_zero same,mul_zero]
  exact Nat.zero_le _

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
