import MettapediaNS.CIVImportedAnnulus

/-!
# The annular C1 bill from the actual classical equation

The three interior estimates `CIV.LV0_level0`, `CIV.LV1_level1` and
`CIV.EV1_velocity_gradient` are reused from Scott Armstrong and Vlad Vicol's
formalization of Serrin's argument. Strictly nested annuli and time windows
produce a bound on a closed annulus up to the terminal time.

The pressure used for the classical equations carries no terminal norm
hypothesis here. A separate original pressure remains in the suitable
solution and terminal energy class used to select the surrounding annulus.
Both descriptions retain exactly the same velocity and zero force.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVClassicalAnnulus

open MeasureTheory Set Filter
open CKN CKN.Foundation.Parabolic CIV CIVImportedEndpoint CIVImportedAnnulus
open scoped ENNReal Topology

/-- The classical unforced equation and a bounded surrounding annulus pay
the complete C1 bill on a smaller closed annulus and a late half-open time
interval. No norm of this classical pressure is assumed. -/
theorem exists_closed_annulus_C1
    {u : ParabolicPoint → Vec3} {p : ParabolicPoint → ℝ}
    (hcl : CIV.IsClassicalSolutionOn u p 0 CIV.unitCylinder)
    {lo hi t₀ Mu : ℝ} (hlo : 0 ≤ lo) (hgap : lo < hi) (hhi : hi < 1)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0)
    (hbdd : ∀ x : Vec3, lo < vec3EuclideanNorm x → vec3EuclideanNorm x < hi →
      ∀ t ∈ Ioo t₀ 0, vec3EuclideanNorm (u (x, t)) ≤ Mu) :
    ∃ ρ R a K : ℝ, lo < ρ ∧ ρ < R ∧ R < hi ∧ a ∈ Ioo t₀ 0 ∧ 0 ≤ K ∧
      ∀ x : Vec3, ρ ≤ vec3EuclideanNorm x → vec3EuclideanNorm x ≤ R →
        ∀ t ∈ Ico a 0, vec3EuclideanNorm (u (x, t)) ≤ K ∧ velSum1 u (x, t) ≤ K := by
  let d := (hi - lo) / 8
  have hd : 0 < d := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hwidth : hi - lo = 8 * d := by dsimp [d]; ring
  obtain ⟨Mf, hMf⟩ := zero_force_c2
  have hvel {A B T : ℝ} (hA : lo ≤ A) (hB : B ≤ hi) (hT : t₀ ≤ T) :
      ∀ x : Vec3, A < vec3EuclideanNorm x → vec3EuclideanNorm x < B →
        ∀ t ∈ Ioo T 0, ∀ i : Fin 3, |u (x, t) i| ≤ Mu := by
    intro x hx1 hx2 t ht i
    exact (abs_apply_le_vec3EuclideanNorm _ i).trans
      (hbdd x (hA.trans_lt hx1) (hx2.trans_le hB) t ⟨hT.trans_lt ht.1, ht.2⟩)
  obtain ⟨W₀, hW₀⟩ := CIV.LV0_level0 hcl hMf ⟨hlo, hgap, hhi⟩ ht₀
    (hvel le_rfl le_rfl le_rfl)
    (a' := lo + d) (b' := hi - d) (t₁' := t₀ / 2)
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith [ht₀.2], by linarith [ht₀.2]⟩
  obtain ⟨W₁, hW₁⟩ := CIV.LV1_level1 hcl hMf
    (a := lo + d) (b := hi - d) (t₁ := t₀ / 2)
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    (hvel (by linarith) (by linarith) (by linarith [ht₀.2])) hW₀
    (a' := lo + 2 * d) (b' := hi - 2 * d) (t₁' := t₀ / 4)
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith [ht₀.2], by linarith [ht₀.2]⟩
  obtain ⟨V₁, hV₁⟩ := CIV.EV1_velocity_gradient hcl
    (a := lo + 2 * d) (b := hi - 2 * d) (t₁ := t₀ / 4)
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    (hvel (by linarith) (by linarith) (by linarith [ht₀.2])) hW₁
    (a' := lo + 3 * d) (b' := hi - 3 * d)
    ⟨by linarith, by linarith, by linarith⟩
  refine ⟨lo + 7 * d / 2, hi - 7 * d / 2, t₀ / 8, max 0 (max Mu V₁),
    by linarith, by linarith, by linarith,
    ⟨by linarith [ht₀.2], by linarith [ht₀.2]⟩, le_max_left _ _, ?_⟩
  intro x hx1 hx2 t ht
  constructor
  · exact (hbdd x (by linarith) (by linarith) t
      ⟨by linarith [ht.1, ht₀.2], ht.2⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hV₁ x (by linarith) (by linarith) t
      ⟨by linarith [ht.1, ht₀.2], ht.2⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The suitable and classical descriptions have the same original velocity.
Only the original pressure appears in terminal energy; the smooth classical
gauge is used solely to obtain the spatial derivative bound. -/
theorem unforced_suitable_closed_annulus_C1
    {q : ℝ} {u : ParabolicPoint → Vec3} {D : ParabolicPoint → Fin 3 → Vec3}
    {p pclassical : ParabolicPoint → ℝ}
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q u D p 0)
    (henergy : CIV.GlobalEnergyClass u D p)
    (hcl : CIV.IsClassicalSolutionOn u pclassical 0 CIV.unitCylinder)
    {R₁ R₀ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₀) (hR₀ : R₀ < 1) :
    ∃ ρ R a K : ℝ, R₁ < ρ ∧ ρ < R ∧ R < R₀ ∧ a ∈ Ioo (-1 : ℝ) 0 ∧ 0 ≤ K ∧
      ∀ x : Vec3, ρ ≤ vec3EuclideanNorm x → vec3EuclideanNorm x ≤ R →
        ∀ t ∈ Ico a 0, vec3EuclideanNorm (u (x, t)) ≤ K ∧ velSum1 u (x, t) ≤ K := by
  obtain ⟨lo, hi, t₀, Mu, hlo, hgap, hhi, ht₀, hbdd⟩ :=
    original_unforced_annulus_bound hsol henergy hcl.1.continuousOn R₁ R₀ hR₁ hR hR₀
  obtain ⟨ρ, R, a, K, hρ, hρR, hRhi, ha, hK, hbound⟩ :=
    exists_closed_annulus_C1 hcl (hR₁.trans hlo.le) hgap (hhi.trans hR₀) ht₀ hbdd
  exact ⟨ρ, R, a, K, hlo.trans hρ, hρR, hRhi.trans hhi,
    ⟨ht₀.1.trans ha.1, ha.2⟩, hK, hbound⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVClassicalAnnulus
