import MettapediaNS.CIVImportedWeakGradient
import CIV.Prerequisites.Serrin.WeakGradientPairing
import CIV.Statements.GlobalEnergyClass

/-!
# Suitable local boxes and the original fluid's gradient

The imported suitable-solution predicate supplies gradient tests and
measurability on interior boxes. A countable exhaustion retains the whole
late time interval. The separate CIV terminal energy class supplies L2;
it is not inferred from compact interior boxes.
-/

set_option autoImplicit false
noncomputable section
namespace Mettapedia.FluidDynamics.NavierStokes.CIVImportedSuitableGradient
open MeasureTheory Set Filter
open CKN.Foundation.Parabolic
open Mettapedia.FluidDynamics.NavierStokes
open CIVCoordinateGradient CIVInnerBallGradient CIVWeakCoordinateGradient
open _root_.NavierStokes.ProblemStatement (VelocityField)
open scoped ContDiff Topology

private theorem coordinateBall_eq (ρ : ℝ) : coordinateBall ρ = vec3Ball 0 ρ := by
  ext x
  simp [coordinateBall, vec3Ball, vec3EuclideanNorm]

private theorem late_time_cover {a : ℝ} (ha : a < 0) :
    (⋃ n : ℕ, Ioo a (a / ((n : ℝ) + 2))) = Ioo a 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact ⟨hn.1, hn.2.trans (div_neg_of_neg_of_pos ha (by positivity))⟩
  · intro ht
    obtain ⟨n, hn⟩ := exists_nat_gt (a / t)
    refine mem_iUnion.mpr ⟨n, ht.1, ?_⟩
    apply (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
    have hlt : a / t < (n : ℝ) + 2 := hn.trans (by linarith)
    simpa only [mul_comm] using (div_lt_iff_of_neg ht.2).mp hlt

/-- Interior suitable boxes supply one common almost-everywhere late time interval. -/
theorem suitable_late_gradient
    {q a ρ : ℝ} {u : ParabolicPoint → Vec3}
    {D : ParabolicPoint → Fin 3 → Vec3} {p : ParabolicPoint → ℝ}
    {f : ParabolicPoint → Vec3}
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q u D p f)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : -1 < a) (ha0 : a < 0) :
    ∀ i : Fin 3, ∀ᵐ t ∂volume.restrict (Ioo a 0),
      CKN.HasWeakGradientOn (coordinateBall ρ)
        (fun x => u (x, t) i) (fun x => D (x, t) i) := by
  intro i
  rw [← late_time_cover ha0, ae_restrict_iUnion_iff]
  intro n
  have hb : a / ((n : ℝ) + 2) < 0 :=
    div_neg_of_neg_of_pos ha0 (by positivity)
  have hbox := CIV.localBox_ball_Ioo hρ hρ1 ha hb
  obtain ⟨_, _, _, _, _, _, _, _, hw⟩ :=
    hsol.2.2.2.2.2.1 _ _ hbox
  simpa only [coordinateBall_eq] using hw i

/-- Measurability comes from actual local boxes, without a terminal extension. -/
theorem suitable_late_gradient_measurable
    {q a ρ : ℝ} {u : ParabolicPoint → Vec3}
    {D : ParabolicPoint → Fin 3 → Vec3} {p : ParabolicPoint → ℝ}
    {f : ParabolicPoint → Vec3}
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q u D p f)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : -1 < a) (ha0 : a < 0) :
    AEStronglyMeasurable D
      (volume.restrict (CKN.spaceTimeSet (coordinateBall ρ) (Ioo a 0))) := by
  have hm (n : ℕ) : AEStronglyMeasurable D (volume.restrict
      (CKN.spaceTimeSet (vec3Ball 0 ρ) (Ioo a (a / ((n : ℝ) + 2))))) := by
    have hb : a / ((n : ℝ) + 2) < 0 :=
      div_neg_of_neg_of_pos ha0 (by positivity)
    have hbox := CIV.localBox_ball_Ioo hρ hρ1 ha hb
    exact (hsol.2.2.2.2.2.1 _ _ hbox).2.1
  have hprod : (⋃ n : ℕ, CKN.spaceTimeSet (vec3Ball 0 ρ)
      (Ioo a (a / ((n : ℝ) + 2)))) =
      CKN.spaceTimeSet (vec3Ball 0 ρ) (Ioo a 0) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      refine ⟨hn.1, ?_⟩
      have ht : z.2 ∈ ⋃ n : ℕ, Ioo a (a / ((n : ℝ) + 2)) :=
        mem_iUnion.mpr ⟨n, hn.2⟩
      rwa [late_time_cover ha0] at ht
    · rintro ⟨hz, ht⟩
      rw [← late_time_cover ha0] at ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨n, hz, hn⟩
  have hall := AEStronglyMeasurable.iUnion hm
  rwa [hprod, ← coordinateBall_eq] at hall

/-- The separate entire-terminal energy bound supplies genuine native matrix L2. -/
theorem suitable_late_gradient_memLp
    {q a ρ : ℝ} {u : ParabolicPoint → Vec3}
    {D : ParabolicPoint → Fin 3 → Vec3} {p : ParabolicPoint → ℝ}
    {f : ParabolicPoint → Vec3}
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q u D p f)
    (henergy : CIV.GlobalEnergyClass u D p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : -1 < a) (ha0 : a < 0) :
    MemLp D 2 (volume.restrict (CKN.spaceTimeSet (coordinateBall ρ) (Ioo a 0))) := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    (suitable_late_gradient_measurable hsol hρ hρ1 ha ha0)).mpr
  simp only [ENNReal.toReal_ofNat]
  have hfull : (∫⁻ z in CIV.unitCylinder, ‖D z‖ₑ ^ (2 : ℝ)) < ⊤ :=
    (lintegral_mono (fun z => le_add_self)).trans_lt henergy.2.1
  have hsub : CKN.spaceTimeSet (coordinateBall ρ) (Ioo a 0) ⊆ CIV.unitCylinder := by
    rw [coordinateBall_eq]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨(vec3Ball_mono hρ1.le) hx, ha.trans ht.1, ht.2⟩
  exact (lintegral_mono_set hsub).trans_lt hfull

/-- Actual suitability and terminal energy feed the original-fluid decay consumer. -/
theorem original_suitable_cylinder_decay
    {u : VelocityField} {a₀ a r ρ q : ℝ}
    {D : ParabolicPoint → Fin 3 → Vec3} {p : ParabolicPoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha₀ : a₀ < a) (ha : -1 < a) (ha0 : a < 0)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρ1 : ρ < 1)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D p 0)
    (henergy : CIV.GlobalEnergyClass
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D p)
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ z in coordinateBall ℓ ×ˢ Ioc (-(ℓ ^ 2)) 0,
      ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) (𝓝[>] 0) (𝓝 0) := by
  apply Mettapedia.FluidDynamics.NavierStokes.CIVImportedWeakGradient.original_ckn_cylinder_decay hu ha₀ ha0 hρ hρr
  · exact suitable_late_gradient_memLp hsol henergy hρ hρ1 ha ha0
  · exact suitable_late_gradient hsol hρ hρ1 ha ha0
  · exact hdecay

end Mettapedia.FluidDynamics.NavierStokes.CIVImportedSuitableGradient
