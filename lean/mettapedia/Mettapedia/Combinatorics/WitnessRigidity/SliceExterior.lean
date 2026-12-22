import Mettapedia.Combinatorics.WitnessRigidity.SliceInterpolate
import Mettapedia.Combinatorics.WitnessRigidity.EnergyMass

/-!
# Strict interpolation when the sample misses part of its affine span

A missing point supplies a linear reading with a level smaller than a
third of the sample. This rules out the equality case of the size bound.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Slice
open Module Finset Lift Observation
variable {Y : Type*} [AddCommGroup Y] [Module F Y] {A : Finset Y} {z : Y}

theorem linear_separates (Y : Type*) [AddCommGroup Y] [Module F Y] : Separates (linear Y) := by
  intro x y n
  obtain ⟨L,h⟩ := Projective.exists_dual_ne_zero F (sub_ne_zero.mpr n)
  exact ⟨L,⟨L,rfl⟩,fun e => h (by rw [map_sub,e,sub_self])⟩

theorem sparse [Finite Y] (a : A.Nonempty) (o : z ∉ A) :
    ∃ L : Y →ₗ[F] F, 3 * #(level A L (L z)) < #A := by
  classical
  let _ := Fintype.ofFinite Y
  let _ := Energy.dual Y
  let w (L : Y →ₗ[F] F) := ∑ x ∈ A, Energy.tr (L (x-z))
  have vanish : ∑ L, w L = 0 := by
    unfold w
    rw [sum_comm]
    refine sum_eq_zero fun x hx => ?_
    have t : x - z ≠ 0 := sub_ne_zero.mpr (fun e => o (e ▸ hx))
    rw [Energy.orthogonal]
    simp only [t,↓reduceIte]
  have eq (L : Y →ₗ[F] F) :
      w L = 3 * (#(level A L (L z)) : ℤ) - #A := by
    have e (x : Y) : Energy.tr (L (x-z)) = (if L x = L z then 3 else 0) - 1 := by
      by_cases h : L x = L z <;> simp [Energy.tr,sub_eq_zero,h]
    unfold w level
    simp only [e,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_comm]
  by_contra! h
  have p := sum_pos' (s := univ) (f := w)
    (fun L _ => by rw [eq]; exact sub_nonneg.mpr (by exact_mod_cast h L))
    ⟨0,mem_univ _,by
      have g : (0 : ℤ) < #A := by exact_mod_cast card_pos.mpr a
      simp [w,Energy.tr]; omega⟩
  exact p.ne' vanish

def InHull (z : Y) (A : Finset Y) :=
  ∀ (L : Y →ₗ[F] F) (b : F), (∀ x ∈ A, L x = b) → L z = b

theorem exterior [Finite Y] {d : ℕ} (a : A.Nonempty) (o : z ∉ A) (h : InHull z A)
    (size : #A ^ 2 ≤ 3 ^ (d+1)) : Fits (linear Y) A d := by
  classical
  obtain ⟨L,l⟩ := sparse a o
  have split : 1 < #(A.image L) := by
    by_contra! e
    obtain ⟨x,hx⟩ := a
    have c : ∀ y ∈ A, L y = L x := fun y hy => card_le_one.mp e _ (mem_image_of_mem L hy) _ (mem_image_of_mem L hx)
    have f : level A L (L z) = A := by
      rw [h L (L x) c,level,filter_true_of_mem]
      exact c
    rw [f] at l
    omega
  have hi : #(A.image L) ≤ 3 := by simpa [F,ZMod.card] using card_le_univ (A.image L)
  have ih := fun (B : Finset Y) (_ : B ⊂ A) (k : ℕ) (e : #B^2 < 3^(k+1)) =>
    interpolate (linear_separates Y) e
  have v : (L : Y → F) ∈ linear Y := ⟨L,rfl⟩
  by_cases b : #(A.image L) = 2
  · obtain ⟨t,m,g⟩ := smallest (a.image L)
    exact cut v split m g (.inr ⟨size,.inl b⟩) ih
  have eq : #(A.image L) = 3 := by omega
  have full : A.image L = univ := eq_univ_of_card _ (by simpa [F,ZMod.card] using eq)
  have m : L z ∈ A.image L := by simp [full]
  have g : #(A.image L) * #(level A L (L z)) < #A := by rw [eq]; exact l
  exact cut v split m g.le (.inr ⟨size,.inr g⟩) ih

end Mettapedia.Combinatorics.WitnessRigidity.Slice
