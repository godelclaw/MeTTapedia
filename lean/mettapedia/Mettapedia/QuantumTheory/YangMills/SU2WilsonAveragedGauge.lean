import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly

/-!
# Gauge reduction of the normalized averaged Wilson law

Within-cell tree gauges fix every retained anchor and preserve the actual
common-endpoint path averages. Product Haar integration therefore removes
only the redundant tree coordinates, while the auxiliary ordered products
and all co-tree links remain integrated. Generated densities retain full
gauge invariance under every finite iteration.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedBlock

lemma mean_gaugeFix {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    mean (gaugeFix U) l=mean U l := by
  rw [gaugeFix,mean_gauge]
  simp only [coordinateGauge_doubleSite,quaternion_one,inv_one,one_mul,mul_one]

lemma density_gaugeFix (n : ℕ) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    density n s (V,gaugeFix U)=density n s (V,U) := by
  simp only [density,ContinuousMap.coe_mk,mean_gaugeFix]

/-- Remove only redundant within-cell tree variables. Both the auxiliary
ordered products and all co-tree links remain integrated with product Haar. -/
theorem integral_rooted (n : ℕ) (F : C(Field (doubleIndex n),ℝ))
    (hF : ∀ U, F (gaugeFix U)=F U) :
    (∫ U : Field (doubleIndex n), F U)=
      ∫ c : SU2WilsonAssembly.ScaleTwo.CoarseConfig n,
        ∫ v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n, F (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v) := by
  have hfixed (c : SU2WilsonAssembly.ScaleTwo.CoarseConfig n) :
      (∫ f : SU2WilsonAssembly.ScaleTwo.Fluctuation n, F (SU2WilsonAssembly.ScaleTwo.chart n (c,f)))=
        ∫ v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n, F (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v) := by
    have h := SU2WilsonAssembly.ScaleTwo.TreeGauge.integral_gaugeFix n c F
    simp_rw [hF] at h
    exact h
  rw [←(SU2WilsonAssembly.ScaleTwo.measurePreserving_chart n).integral_comp' F]
  rw [integral_prod (fun p : SU2WilsonAssembly.ScaleTwo.CoarseConfig n ×
    SU2WilsonAssembly.ScaleTwo.Fluctuation n => F (SU2WilsonAssembly.ScaleTwo.chart n p))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _
        (F.continuous.comp (WilsonBlockElimination.PairedLinks.continuous_chart (blockIndexEquiv 4 n))))]
  exact integral_congr_ae (ae_of_all _ hfixed)

/-- The reduction is for the actual averaged kernel at an arbitrary retained
field. No reverse normalization or new Jacobian is assumed. -/
theorem coarseDensity_rooted (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ U, W (gaugeFix U)=W U) (V : Field n) :
    coarseDensity n s W V=
      ∫ c : SU2WilsonAssembly.ScaleTwo.CoarseConfig n,
        ∫ v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n,
          W (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v)*
            density n s (V,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v) := by
  let F : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U => W U*density n s (V,U), W.continuous.mul
      ((density n s).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hF : ∀ U, F (gaugeFix U)=F U := by
    intro U
    simp only [F,ContinuousMap.coe_mk,hW,density_gaugeFix]
  exact integral_rooted n F hF

/-- The original fine Wilson weight is retained in this exact product-Haar
reduction of the newly averaged integration law. -/
theorem wilson_coarseDensity_rooted (n : ℕ) (β s : ℝ) (V : Field n) :
    coarseDensity n s (SU2WilsonAveragedBlock.wilsonDensity n β) V=
      ∫ c : SU2WilsonAssembly.ScaleTwo.CoarseConfig n,
        ∫ v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n,
          SU2WilsonAveragedBlock.wilsonDensity n β (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v)*
            density n s (V,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v) := by
  apply coarseDensity_rooted
  intro U
  exact SU2WilsonAssembly.ScaleTwo.fineDensity_gauge n β (coordinateGauge U) U

lemma measurePreserving_gaugeAct {n : ℕ} (g : Site 4 n → SU2) :
    MeasurePreserving (WilsonDyadicGeometry.gaugeAct g) (volume : Measure (Field n)) volume := by
  exact measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    (fun l => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))

/-- Haar covariance of the actual averaged marginal for a supplied fine gauge. -/
theorem coarseDensity_gauge_restriction (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (g : Site 4 (doubleIndex n) → SU2) (hW : ∀ U, W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V : Field n) :
    coarseDensity n s W (WilsonDyadicGeometry.gaugeAct (fun x => g (doubleSite x)) V)=
      coarseDensity n s W V := by
  let H : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U => W U*density n s (WilsonDyadicGeometry.gaugeAct (fun x => g (doubleSite x)) V,U),
      W.continuous.mul ((density n s).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hm := measurePreserving_gaugeAct g
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Field (doubleIndex n))))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ U, H U)=∫ U, W U*density n s (V,U)
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with U
  change W (WilsonDyadicGeometry.gaugeAct g U)*
    density n s (WilsonDyadicGeometry.gaugeAct (fun x => g (doubleSite x)) V,
      WilsonDyadicGeometry.gaugeAct g U)=_
  rw [hW,density_gauge]

/-- Gauge invariance is preserved by the actual averaging step, including
all interactions already generated in its fine density. -/
theorem coarseDensity_gauge (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ (g : Site 4 (doubleIndex n) → SU2) U, W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (g : Site 4 n → SU2) (V : Field n) :
    coarseDensity n s W (WilsonDyadicGeometry.gaugeAct g V)=coarseDensity n s W V := by
  let gf : Site 4 (doubleIndex n) → SU2 :=
    Function.extend (doubleSite (d := 4) (n := n)) g (fun _ => 1)
  have hg : (fun x => gf (doubleSite x))=g :=
    funext (fun x => doubleSite_injective.extend_apply g (fun _ => 1) x)
  have h := coarseDensity_gauge_restriction n s W gf (hW gf) V
  rw [hg] at h
  exact h

/-- Every density in the finite normalized-kernel chain remains gauge
invariant, so the same rooted Haar reduction can be reused at each level. -/
theorem chain_density_gauge (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j),ℝ)),
    (∀ (g : Site 4 (scaleIndex n j) → SU2) U, W (WilsonDyadicGeometry.gaugeAct g U)=W U) →
    ∀ (g : Site 4 n → SU2) (V : Field n),
      SU2WilsonAveragedChain.density n s j W (WilsonDyadicGeometry.gaugeAct g V)=
        SU2WilsonAveragedChain.density n s j W V := by
  intro j
  induction j with
  | zero => intro W hW g V;exact hW g V
  | succ j ih =>
    intro W hW g V
    exact ih (coarseDensity (scaleIndex n j) s W) (coarseDensity_gauge _ _ W hW) g V

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge
