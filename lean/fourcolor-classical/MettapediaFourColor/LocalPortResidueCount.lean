import MettapediaFourColor.LocalPortResidueSlice

/-!
# Each pair of ratios collides one time in three

Translate within the slice by zero, once, and twice along its
separating direction. Exactly one of the three translations makes
the two selected values agree.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

variable {p y : I → K} [Fintype I]

def slice (W : Submodule K (I → K)) (i : I) (a : K) :=
  Finset.univ.filter fun x => x ∈ W ∧ x i = a

theorem mem_slice {x : I → K} : x ∈ slice W i a ↔ x ∈ W ∧ x i = a := by
  simp [slice]

theorem translate_sum (p : y ∈ W) (h : y i = 0) (a : K) (f : (I → K) → ℕ) :
    ∑ x ∈ slice W i a, f (x + y) = ∑ x ∈ slice W i a, f x := by
  apply Finset.sum_equiv (Equiv.addRight y)
  · intro x
    rw [mem_slice,mem_slice]
    change (x ∈ W ∧ x i = a) ↔ x + y ∈ W ∧ (x + y) i = a
    rw [Pi.add_apply,h,add_zero]
    exact and_congr_left' (W.add_mem_iff_left p).symm
  · intros; rfl

def tie (u v : K) : ℕ := if u = v then 1 else 0

theorem once : ∀ l r u v : K, u ≠ v →
    tie l r + tie (l + u) (r + v) + tie (l - u) (r - v) = 1 :=
  by decide +kernel

theorem ratio_count (w : y ∈ W) (e : y i = 0) (h : ratio p y j ≠ ratio p y k) (a : K) :
    3 * (∑ x ∈ slice W i a, tie (ratio p x j) (ratio p x k)) = (slice W i a).card := by
  let f (x : I → K) := tie (ratio p x j) (ratio p x k)
  have every (x : I → K) : f x + f (x + y) + f (x + -y) = 1 := by
    simpa only [f,ratio,Pi.add_apply,Pi.neg_apply,add_div,neg_div,sub_eq_add_neg]
      using once (ratio p x j) (ratio p x k) _ _ h
  have t := Finset.sum_congr (s₁ := slice W i a) rfl (fun x _ => every x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,translate_sum w e a f,
    translate_sum (W.neg_mem w) (i := i) (by simp [e]) a f] at t
  change 3 * (∑ x ∈ slice W i a, f x) = _
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at t
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
