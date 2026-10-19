import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock

/-!
# Quartic Wilson modes invisible to the linear curl

Spatially constant logarithms in two different color directions have zero
Maxwell energy and positive Wilson action. The exact plaquette cost is
`2*sin(t)^4`. These examples exist in every positive logarithmic radius,
so a relative upper comparison with linear Maxwell energy alone is false.
The result does not refute stability of a block map; it requires retaining
commutator curvature in a nonlinear comparison.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Quaternion Classical
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonQuarticModes
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonBlockIntegration

def colorAxis (i : Fin 3) (t : ℝ) : Vector := PiLp.single 2 i t

lemma norm_colorAxis (i : Fin 3) (t : ℝ) : ‖colorAxis i t‖=|t| := by
  simpa only [colorAxis,Real.norm_eq_abs] using PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) i t

lemma quaternion_axis2 {t : ℝ} (ht : 0≤t) :
    quaternion (expChart (colorAxis 2 t))=(⟨Real.cos t,Real.sin t,0,0⟩ : ℍ) := by
  rw [quaternion_expChart,Quaternion.exp_of_re_eq_zero _ (imaginary_re _),norm_imaginary,
    norm_colorAxis,abs_of_nonneg ht]
  by_cases h0 : t=0
  · subst t;simp [colorAxis,imaginary];rfl
  · apply Quaternion.ext <;>
      simp [colorAxis,imaginary]
    field_simp [h0]

lemma quaternion_axis1 {t : ℝ} (ht : 0≤t) :
    quaternion (expChart (colorAxis 1 t))=(⟨Real.cos t,0,Real.sin t,0⟩ : ℍ) := by
  rw [quaternion_expChart,Quaternion.exp_of_re_eq_zero _ (imaginary_re _),norm_imaginary,
    norm_colorAxis,abs_of_nonneg ht]
  by_cases h0 : t=0
  · subst t;simp [colorAxis,imaginary];rfl
  · apply Quaternion.ext <;>
      simp [colorAxis,imaginary]
    field_simp [h0]

lemma quartic_commutator {t : ℝ} (ht : 0≤t) :
    potential (expChart (colorAxis 2 t)*expChart (colorAxis 1 t)*
      (expChart (colorAxis 2 t))⁻¹*(expChart (colorAxis 1 t))⁻¹)=2*(Real.sin t)^4 := by
  have h := commutator_potential_norm (expChart (colorAxis 2 t)) (expChart (colorAxis 1 t))
  rw [quaternion_axis2 ht,quaternion_axis1 ht] at h
  have he (q : ℍ) : ‖q‖^2=Quaternion.normSq q := by
    rw [pow_two,Quaternion.normSq_eq_norm_mul_self]
  rw [he,Quaternion.normSq_def'] at h
  simp only [Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] at h
  nlinarith

def constantLogField (n : ℕ) (t : ℝ) : Link 4 n → Vector :=
  fun l => if l.2=0 then colorAxis 2 t else if l.2=1 then colorAxis 1 t else 0

lemma constantLogField_norm (n : ℕ) {t : ℝ} (ht : 0≤t) (l : Link 4 n) :
    ‖constantLogField n t l‖≤t := by
  unfold constantLogField
  split_ifs <;> simp only [norm_colorAxis,abs_of_nonneg ht,norm_zero] <;> first | exact le_refl t | exact ht

lemma constantLogField_curl (n : ℕ) (t : ℝ) (c : Fin 3) (p : Plaquette 4 n) :
    curl (fun l => constantLogField n t l c) p=0 := by
  simp only [curl,curlAt,constantLogField]
  ring

lemma constantLogField_energy (n : ℕ) (t : ℝ) (c : Fin 3) :
    MaxwellAveragedBlock.energy (fun l => constantLogField n t l c)=0 := by
  simp only [MaxwellAveragedBlock.energy,constantLogField_curl,zero_pow (by decide : 2≠0),Finset.sum_const_zero]

lemma constantLogField_plaquette {t : ℝ} (ht : 0≤t) (n : ℕ) :
    potential (holonomy (fun i => expChart (constantLogField n t
      (linkAt (0,⟨(0,1),by decide⟩) i))))=2*(Real.sin t)^4 := by
  change potential (expChart (colorAxis 2 t)*expChart (colorAxis 1 t)*
    (expChart (colorAxis 2 t))⁻¹*(expChart (colorAxis 1 t))⁻¹)=_
  exact quartic_commutator ht

lemma constantLogField_action_pos (n : ℕ) {t : ℝ} (ht : 0<t) (hpi : t<Real.pi) :
    0<SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>expChart (constantLogField n t l)) := by
  have hp : 0<2*(Real.sin t)^4 := mul_pos (by norm_num) (pow_pos (Real.sin_pos_of_pos_of_lt_pi ht hpi) _)
  rw [←constantLogField_plaquette ht.le n] at hp
  exact hp.trans_le (SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n
    (fun l=>expChart (constantLogField n t l)) ((0 : Site 4 n),⟨(0,1),by decide⟩))

/-- Arbitrarily small link logarithms still contain a genuine quartic sector
that cannot be controlled by their linear Maxwell curl alone. -/
theorem not_maxwell_upper_comparison (n : ℕ) {r : ℝ} (hr : 0<r) :
    ¬∃ C : ℝ, ∀ A : Link 4 n → Vector,(∀ l,‖A l‖≤r) →
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>expChart (A l))≤
        C*∑ c : Fin 3,MaxwellAveragedBlock.energy (fun l=>A l c) := by
  rintro ⟨C,hC⟩
  let t := min r (Real.pi/2)
  have ht : 0<t := lt_min hr (half_pos Real.pi_pos)
  have hpi : t<Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hb := hC (constantLogField n t) (fun l => (constantLogField_norm n ht.le l).trans (min_le_left _ _))
  simp only [constantLogField_energy,Finset.sum_const_zero,mul_zero] at hb
  exact (not_le_of_gt (constantLogField_action_pos n ht hpi)) hb

end Mettapedia.QuantumTheory.YangMills.SU2WilsonQuarticModes
