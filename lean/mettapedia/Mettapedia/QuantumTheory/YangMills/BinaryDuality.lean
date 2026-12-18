import Mettapedia.QuantumTheory.YangMills.BinaryFlux

/-!
# Duality with binary periods

Keep every period in the finite Fourier transform. An intersection
identity and a lower bound on the number of images are enough to
identify every contributing mode, using only sums of signs.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.BinaryFlux

open TwistPlanes (Bit sign sign_add)

variable {I P G H : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]
  [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {d : G →+ Bits I} {e : H →+ Bits I} {s t : Bits P →+ Bits I}

structure Paired (d : G →+ Bits I) (e : H →+ Bits I) (s t : Bits P →+ Bits I) : Prop where
  left : Function.Injective d
  right : Function.Injective e
  cross : ∀ a x b y, inner (s a + d x) (t b + e y) = inner a b
  size : Fintype.card (Bits I) ≤ Fintype.card (Bits P) * Fintype.card G * Fintype.card H

namespace Paired

variable (h : Paired d e s t)

def coeff (d : G →+ Bits I) (s : Bits P →+ Bits I) (k : Bits P) (y : Bits I) :=
  ∑ a, ∑ x, chi k a * chi (s a+d x) y

omit [DecidableEq I] in
theorem coeff_nonneg (k : Bits P) (y : Bits I) :
    0 ≤ coeff d s k y := by
  let j : Bits P × G →+ Bit := {
    toFun := fun p => inner k p.1 + inner y (s p.1 + d p.2)
    map_zero' := by simp [inner]
    map_add' := by
      intro p q
      simp only [Prod.fst_add,Prod.snd_add,map_add,inner_add]
      abel }
  have hz : coeff d s k y = ∑ p, sign (j p) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    change _ = sign (inner k a + inner y (s a + d x))
    rw [sign_add,inner_comm y]; rfl
  rw [hz]
  by_cases hh : ∀ p, j p = 0
  · simp [hh,sign]
  obtain ⟨p,hp⟩ := not_forall.mp hh
  have he : ∑ q, sign (j (p+q)) = ∑ q, sign (j q) :=
    Equiv.sum_comp (Equiv.addLeft p) (fun q => sign (j q))
  have hs : sign (j p) = -1 := by simp [sign,hp]
  simp only [map_add,sign_add,hs,neg_one_mul,sum_neg_distrib] at he
  linarith

include h

theorem unique {a : Bits P} {x : G} (hz : s a + d x = 0) : a = 0 ∧ x = 0 := by
  have ha : a = 0 := by
    by_contra hn
    have hc (b : Bits P) : chi a b = 1 := by
      rw [chi,← h.cross a x b 0,hz]
      exact zero_chi _
    have hv := vanish _ hn
    simp [hc] at hv
  rw [ha,map_zero,zero_add] at hz
  exact ⟨ha,h.left (hz.trans (map_zero d).symm)⟩

theorem total (k : Bits P) : ∑ y, coeff d s k y = (Fintype.card (Bits I) : ℝ) := by
  unfold coeff
  rw [sum_comm,sum_eq_single 0]
  · rw [sum_comm,sum_eq_single 0]
    · simp
    · intro x _ hx
      rw [← mul_sum,vanish _ (fun he => hx (h.unique he).2),mul_zero]
    · simp
  · intro a _ ha
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [← mul_sum,vanish _ (fun he => ha (h.unique he).1),mul_zero]
  · simp

theorem on_image (k : Bits P) (z : H) :
    coeff d s k (t k+e z) = (Fintype.card (Bits P) : ℝ) * Fintype.card G := by
  have hv (a : Bits P) (x : G) : chi (s a+d x) (t k+e z) = chi k a := by
    rw [chi,h.cross,inner_comm,chi]
  simp only [coeff,hv,← chi_add,dup,chi_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem supported (k : Bits P) (F : Bits I → ℝ) :
    ∑ y, coeff d s k y * F y =
      (Fintype.card (Bits P) : ℝ) * Fintype.card G * average e F (t k) := by
  let f (z : H) := t k + e z
  let a := univ.image f
  have ha : a ⊆ univ := subset_univ _
  have hf : Function.Injective f := by
    intro x y he
    exact h.right (add_left_cancel he)
  have he : ∑ y ∈ a, coeff d s k y =
      (Fintype.card (Bits P) : ℝ) * Fintype.card G * Fintype.card H := by
    unfold a
    rw [sum_image hf.injOn]
    simp only [f,h.on_image,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hz : ∑ y ∈ univ \ a, coeff d s k y = 0 := by
    have hh := sum_sdiff (f := coeff d s k) ha
    rw [he,h.total] at hh
    have hu : (Fintype.card (Bits I) : ℝ) ≤
        (Fintype.card (Bits P) : ℝ) * Fintype.card G * Fintype.card H := by
      exact_mod_cast h.size
    exact le_antisymm (by linarith) (sum_nonneg fun _ _ => coeff_nonneg _ _)
  rw [← sum_subset ha (f := fun y => coeff d s k y * F y) (by
    intro y hy hn
    rw [(sum_eq_zero_iff_of_nonneg (fun _ _ => coeff_nonneg _ _)).mp hz y
      (mem_sdiff.mpr ⟨hy,hn⟩),zero_mul])]
  unfold a
  rw [sum_image hf.injOn]
  simp only [f,h.on_image,average,mul_sum]

/-- Every period is retained. The two averages are sums over distinct
curvatures, with no division by the sizes of the two groups. -/
theorem poisson (k : Bits P) (F : Bits I → ℝ) :
    (Fintype.card (Bits I) : ℝ) * hat (fun a => average d F (s a)) k =
      (Fintype.card (Bits P) : ℝ) * Fintype.card G * average e (hat F) (t k) := by
  rw [← h.supported]
  unfold coeff
  simp only [sum_mul]
  rw [sum_comm]
  unfold hat
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [average, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  change _ = chi k a * hat (hat F) (s a+d x)
  rw [invert, mul_left_comm]

theorem duality {u : ℝ} (hu : 0 ≤ u) (k : Bits P) :
    (Fintype.card (Bits I) : ℝ) * hat (fun a => part d u (s a)) k =
      (Fintype.card (Bits P) : ℝ) * Fintype.card G * (1+u)^Fintype.card I *
        part e (swap u) (t k) := by
  unfold part
  rw [h.poisson, mul_assoc]
  simp only [average,dual hu,← mul_sum,mul_assoc]

theorem normalized {u : ℝ} (hu : 0 ≤ u) (k : Bits P) :
    hat (fun a => part d u (s a)) k * part e (swap u) 0 =
      hat (fun a => part d u (s a)) 0 * part e (swap u) (t k) := by
  have hp : (0 : ℝ) < Fintype.card (Bits I) := by positivity
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc,← mul_assoc,h.duality hu k,h.duality hu 0,map_zero,mul_right_comm]

end Paired
end Mettapedia.QuantumTheory.YangMills.BinaryFlux
