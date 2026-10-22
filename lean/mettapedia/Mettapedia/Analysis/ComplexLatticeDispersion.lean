import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex perturbations of lattice dispersion

The Laurent dispersion `2-z-z⁻¹` equals the squared lattice gradient on
unit phases. Multiplying the phase by `exp(w)` preserves three quarters
of this real quadratic form, at the cost of `6*norm(w)^2`, for `norm(w)<=1`.
The linear perturbation is paid by the gradient, before taking absolute
values. This estimate is independent of the phase and any lattice volume.
-/

set_option autoImplicit false
noncomputable section
namespace Mettapedia.Analysis.ComplexLatticeDispersion

def dispersion (z : ℂ) : ℂ := 2-z-z⁻¹

lemma dispersion_eq_real {v : ℂ} (hv : ‖v‖=1) :
    dispersion v=((‖v-1‖^2:ℝ):ℂ) := by
  rw [dispersion,Complex.inv_eq_conj hv,Complex.norm_sub_one_sq_eq_of_norm_eq_one hv]
  apply Complex.ext <;> simp
  ring

lemma dispersion_exp_identity (v z : ℂ) :
    dispersion (v*Complex.exp z)-dispersion v+(v-v⁻¹)*z=
      -v*(Complex.exp z-1-z)-v⁻¹*(Complex.exp (-z)-1+z) := by
  simp only [dispersion,mul_inv_rev,←Complex.exp_neg]
  ring

lemma norm_inv_difference {v : ℂ} (hv : ‖v‖=1) : ‖v-v⁻¹‖≤2*‖v-1‖ := by
  calc
    _=‖(v-1)+(1-v⁻¹)‖:=by congr 1;ring
    _≤‖v-1‖+‖1-v⁻¹‖:=norm_add_le _ _
    _=2*‖v-1‖:=by
      rw [Complex.inv_eq_conj hv]
      have h : ‖1-star v‖=‖v-1‖ := by
        rw [norm_sub_rev,←star_one,←star_sub,norm_star,star_one]
      simp only [Complex.star_def] at h
      rw [h];ring

/-- Absolute complex variation, with its phase-gradient factor retained. -/
theorem dispersion_exp_sub_norm_le {v z : ℂ} (hv : ‖v‖=1) (hz : ‖z‖≤1) :
    ‖dispersion v-dispersion (v*Complex.exp z)‖≤2*‖v-1‖*‖z‖+2*‖z‖^2 := by
  have he:=dispersion_exp_identity v z
  have hp:=Complex.norm_exp_sub_one_sub_id_le hz
  have hm:=Complex.norm_exp_sub_one_sub_id_le (show ‖-z‖≤1 by simpa using hz)
  have hm' : ‖Complex.exp (-z)-1+z‖≤‖z‖^2:=by simpa only [sub_neg_eq_add,norm_neg] using hm
  have hr : ‖dispersion (v*Complex.exp z)-dispersion v+(v-v⁻¹)*z‖≤2*‖z‖^2 := by
    rw [he]
    calc
      _≤‖-v*(Complex.exp z-1-z)‖+‖v⁻¹*(Complex.exp (-z)-1+z)‖:=norm_sub_le _ _
      _≤2*‖z‖^2:=by
        simp only [norm_mul,norm_neg,norm_inv,hv,one_mul,inv_one]
        linarith
  have hd : ‖dispersion v-dispersion (v*Complex.exp z)‖≤2*‖v-1‖*‖z‖+2*‖z‖^2 := by
    have hh : dispersion v-dispersion (v*Complex.exp z)=
        (v-v⁻¹)*z-(dispersion (v*Complex.exp z)-dispersion v+(v-v⁻¹)*z) := by ring
    rw [hh]
    calc
      _≤‖(v-v⁻¹)*z‖+‖dispersion (v*Complex.exp z)-dispersion v+(v-v⁻¹)*z‖:=norm_sub_le _ _
      _≤2*‖v-1‖*‖z‖+2*‖z‖^2:=by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (norm_inv_difference hv) (norm_nonneg _)) hr
  exact hd

/-- A local complex perturbation pays a quadratic error, uniformly in phase. -/
theorem dispersion_exp_re_lower {v z : ℂ} (hv : ‖v‖=1) (hz : ‖z‖≤1) :
    (3/4:ℝ)*‖v-1‖^2-6*‖z‖^2≤(dispersion (v*Complex.exp z)).re := by
  have hd:=dispersion_exp_sub_norm_le hv hz
  have hRe:=(Complex.re_le_norm (dispersion v-dispersion (v*Complex.exp z))).trans hd
  rw [Complex.sub_re,dispersion_eq_real hv,Complex.ofReal_re] at hRe
  nlinarith [sq_nonneg (‖v-1‖/2-2*‖z‖)]

#print axioms dispersion_exp_re_lower

end Mettapedia.Analysis.ComplexLatticeDispersion
