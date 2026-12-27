import Mettapedia.ProbabilityTheory.GaussianSections
import Mettapedia.ProbabilityTheory.GaugeIntegration

/-!
# Gaussian elimination with held boundary values

A joint density admits two gauge sections. In one, integrate a normalized
sequence of interior draws and the incoming interior variables. In the
other, integrate the free history at fixed terminal field, then the
terminal interior variables. Only the two algebraic factorizations of
the density and the stationary energy are inputs to the comparison.
The resulting equality includes the peak, both interior determinants
and the determinant of the full history.
-/

open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace Mettapedia.ProbabilityTheory.GaussianSections

open GaugeIntegration GaugeIntegration.Forest

variable (μ : Measure ℝ) [μ.IsAddHaarMeasure] {C : Type*} [Fintype C]

/-- Product of normalized transition densities on the discrepancies
from the predicted positions. -/
def draws (b : C → ℝ) (r : C → (C → ℝ) → ℝ) (z : C → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, Real.sqrt (b i) / unitMass μ *
    Real.exp (-(b i / 2) * (z i - r i z) ^ 2))

@[fun_prop] lemma measurable_draws (b : C → ℝ) {r : C → (C → ℝ) → ℝ}
    (hr : ∀ i, Measurable (r i)) : Measurable (draws μ b r) := by
  unfold draws
  refine Measurable.ennreal_ofReal (Finset.measurable_fun_prod _ ?_)
  intro i _
  have := hr i
  fun_prop

theorem normalized {b : C → ℝ} (hb : ∀ i, 0 < b i)
    {r : C → (C → ℝ) → ℝ} (hr : ∀ i, Measurable (r i)) (rank : C → ℕ)
    (past : ∀ i x y, (∀ j, rank j < rank i → x j = y j) → r i x = r i y) :
    (∫⁻ z, draws μ b r z ∂law μ C) = 1 := by
  have hp := unitMass_pos μ
  refine triangular_density (fun _ => μ) rank (fun i z u => u - r i z)
    (fun i => measurable_snd.sub ((hr i).comp measurable_fst)) ?_
    (fun _ _ => measurePreserving_sub_right μ _)
    (fun i x => Real.sqrt (b i) / unitMass μ * Real.exp (-(b i / 2) * x ^ 2))
    (fun _ => by fun_prop) (fun _ _ => by positivity) ?_
  · intro i x y h
    rw [past i x y h]
  · intro i
    rw [integral_const_mul, scalar_mass μ (hb i), div_mul_div_cancel₀ hp.ne',
      div_self (Real.sqrt_pos.mpr (hb i)).ne']

variable {A B L N E I : Type*} [Fintype A] [Fintype B] [Fintype L] [Fintype N]
  [Fintype E] [Fintype I] [DecidableEq B] [DecidableEq L] [DecidableEq N]
  {D : Ends E I}

theorem exterior
    (P : Forest D (A ⊕ B ⊕ C)) (Q : Forest D (L ⊕ N))
    (F : (E → ℝ) → ℝ≥0∞) (hf : Measurable F) (inv : ∀ g x, F (D.shift g x) = F x)
    (w : (A → ℝ) → ℝ≥0∞) (hw : Measurable w)
    {Hin : Matrix B B ℝ} (hi : Hin.PosDef) (u : (A → ℝ) → B → ℝ) (e : (A → ℝ) → ℝ)
    (hmin : Measurable fun x => minimum Hin (u x) (e x))
    {b : C → ℝ} (hb : ∀ i, 0 < b i) (rank : C → ℕ)
    (r : (A → ℝ) → (B → ℝ) → C → (C → ℝ) → ℝ) (hr : ∀ x y i, Measurable (r x y i))
    (past : ∀ x y i z z', (∀ j, rank j < rank i → z j = z' j) → r x y i z = r x y i z')
    (fac : ∀ x y z, F (P.fixAdd (join x (join y z))) =
      w x * weight (energy Hin (u x) (e x) y) * draws μ b (r x y) z)
    {H : Matrix N N ℝ} (hh : H.PosDef) (peak : ℝ≥0)
    (v : (L → ℝ) → N → ℝ) (d : (L → ℝ) → ℝ)
    (full : ∀ l n, F (Q.fixAdd (join l n)) = peak * weight (energy H (v l) (d l) n))
    {Hout : Matrix L L ℝ} (ho : Hout.PosDef) (t : L → ℝ) (a : ℝ)
    (stationary : ∀ l, minimum H (v l) (d l) = energy Hout t a l) :
    ENNReal.ofReal (mass μ Hin) *
      (∫⁻ x, w x * weight (minimum Hin (u x) (e x)) ∂law μ A) =
      (peak * ENNReal.ofReal (mass μ H)) *
        (ENNReal.ofReal (mass μ Hout) * weight (minimum Hout t a)) := by
  refine Forest.exteriorAdd μ P Q F hf inv w (fun x => weight (minimum Hin (u x) (e x)))
    (fun x y => weight (energy Hin (u x) (e x) y)) (fun x y => draws μ b (r x y))
    (fun l => weight (energy Hout t a l)) _ _ _ _ hw (measurable_weight.comp hmin)
    (fun _ => measurable_weight.comp (continuous_energy _ _ _).measurable)
    (fun x y => measurable_draws μ _ (hr x y))
    (measurable_weight.comp (continuous_energy _ _ _).measurable) fac
    (fun x y => normalized μ hb (hr x y) rank (past x y))
    (fun _ => affine μ hi _ _) ?_ (affine μ ho _ _)
  intro l
  simp_rw [full]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, law, affine μ hh,
    stationary, mul_assoc]


variable {U : Type*} [Fintype U]

/-- Comparison on frozen coordinates `A`, with active variables `U`. The
actual weight `T` can vanish off a restricted chart. The comparison can
use a trial chosen separately at each frozen configuration. In particular
one can use `fixed_fill` to verify the inner estimate without calculating
the determinant of the active block of the exterior quadratic. The same
two Gaussian normalization factors as in `exterior` are retained. -/
theorem frozen {W : (A ⊕ U → ℝ) → ℝ≥0∞} (hw : Measurable W)
    {T : (A → ℝ) → ℝ≥0∞} {a b : ℝ≥0∞}
    (exactMass : a * (∫⁻ u, W u ∂law μ (A ⊕ U)) = b)
    (ε : ℝ)
    (test : ∀ x, T x ≠ 0 → T x ≤ weight (-ε) * ∫⁻ y, W (join x y) ∂law μ U) :
    a * (∫⁻ x, T x ∂law μ A) ≤ ENNReal.ofReal (Real.exp ε) * b := by
  have he := measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ U => μ)
  have hs : (∫⁻ u, W u ∂law μ (A ⊕ U)) =
      (∫⁻ x, ∫⁻ y, W (join x y) ∂law μ U ∂law μ A) :=
    (he.lintegral_comp hw).symm.trans (lintegral_prod _ (hw.comp he.measurable).aemeasurable)
  rw [← exactMass, hs, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun x => ?_) _
  by_cases ht : T x = 0
  · exact ht.le.trans zero_le
  simpa only [weight, neg_neg] using test x ht

end Mettapedia.ProbabilityTheory.GaussianSections
