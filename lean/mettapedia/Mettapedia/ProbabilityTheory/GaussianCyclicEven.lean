import Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant

/-!
# Even-cycle comparison of Gaussian Stieltjes determinants

For an even cyclic extent, a negative real radius has nonnegative even
power. Each real spectral root outside the physical interval therefore
has its own character-product comparison, without positive-root partners.
The finite Hermitian representation gives the same comparison for the
complete cleared Stieltjes determinant. Every pole multiplicity and zero
periodic reference product remains present.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter
open scoped Classical Matrix ComplexOrder Topology

namespace Mettapedia.ProbabilityTheory.GaussianCyclicEven
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination
open Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant

/-- On an even cycle, every real root outside the physical interval has
its smallest complete character-product norm at the periodic phase. -/
lemma cyclicRootProduct_even_mono (N : ℕ) [NeZero N] (hN : Even N) (t : ℝ)
    (ht : t≤-1 ∨ 1≤t) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicRootProduct N t 1‖≤‖cyclicRootProduct N t z‖ := by
  rcases ht with ht|ht
  · rcases eq_or_lt_of_le ht with rfl|ht
    · have hp : 0≤(-1:ℝ)^N:=by rw [hN.neg_pow];positivity
      have he : ((-1:ℝ)+(-1)⁻¹)/2=-1:=by norm_num
      simpa only [he] using
        cyclicRootProduct_norm_mono_of_power_nonneg N (-1) (by norm_num) hp z hz
    · let a:=-2*t-2
      have ha : 0<a:=by dsimp only [a];linarith only [ht]
      let r:=-massRadius a
      have hrpos:=massRadius_pos a ha
      have hr : r≠0:=neg_ne_zero.mpr hrpos.ne'
      have hp : 0≤r^N:=by dsimp only [r];rw [hN.neg_pow];positivity
      have he : (r+r⁻¹)/2=t:=by
        dsimp only [r]
        rw [inv_neg]
        have h:=massRadius_parameter a ha
        dsimp only [a] at h
        linarith only [h]
      simpa only [he] using cyclicRootProduct_norm_mono_of_power_nonneg N r hr hp z hz
  · rcases eq_or_lt_of_le ht with rfl|ht
    · simpa only [inv_one,one_add_one_eq_two,div_self (by norm_num : (2:ℝ)≠0)] using
        cyclicRootProduct_norm_mono_of_power_nonneg N 1 (by norm_num) (by positivity) z hz
    · exact cyclicRootProduct_positive_mono N t ht z hz

/-- The full cleared Stieltjes determinant product is ordered at even
extent. No definiteness of the constant, simple roots or signed pairing
of negative roots is required. -/
theorem cyclicBlockProduct_even_norm_mono {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (N : ℕ) [NeZero N] (hN : Even N) (C : Matrix m m ℂ) (hunit : IsUnit C.det) (hC : C.IsHermitian)
    (V : Matrix p m ℂ) (t : p → ℝ)
    (hgap : ∀i,(spectralMatrix_hermitian C hC V t).eigenvalues i≤-1 ∨
      1≤(spectralMatrix_hermitian C hC V t).eigenvalues i) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicBlockProduct N C V t 1‖≤‖cyclicBlockProduct N C V t z‖ := by
  rw [cyclicBlockProduct_eigenvalues N C hunit hC V t 1,
    cyclicBlockProduct_eigenvalues N C hunit hC V t z,norm_mul,norm_mul,norm_prod,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀
  · intro _ _;exact norm_nonneg _
  · intro i _;exact cyclicRootProduct_even_mono N hN _ (hgap i) z hz
end Mettapedia.ProbabilityTheory.GaussianCyclicEven

#print axioms Mettapedia.ProbabilityTheory.GaussianCyclicEven.cyclicBlockProduct_even_norm_mono
