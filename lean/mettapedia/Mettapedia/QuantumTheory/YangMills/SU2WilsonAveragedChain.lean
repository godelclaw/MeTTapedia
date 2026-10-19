import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicObservableFlow

/-!
# Iterated normalized SU(2) averaging

Every step uses the actual full-cell stochastic kernel and retains its
generated density. Marks are transported by their conditional expectations.
The all-depth absolute covariance budget is a variance budget; it does not
assert spatial decay.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonBlockElimination WilsonEliminationRoutes Mettapedia.GSLT.Ultrainfinite

/-- Densities are generated recursively by the normalized full-cell kernel. -/
def density (n : ℕ) (s : ℝ) : (j : ℕ) → C(Field (scaleIndex n j), ℝ) → C(Field n, ℝ)
  | 0,W => W
  | j+1,W => density n s j (coarseDensity (scaleIndex n j) s W)

theorem density_pos (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ)),
    (∀ U, 0 < W U) → ∀ V, 0 < density n s j W V := by
  intro j
  induction j with
  | zero => intro W hW; exact hW
  | succ j ih => intro W hW; exact ih _ (coarseDensity_pos (scaleIndex n j) s W hW)

def mark (n : ℕ) (s : ℝ) : (j : ℕ) →
    (W : C(Field (scaleIndex n j), ℝ)) → (∀ U, 0 < W U) →
    C(Field (scaleIndex n j), ℝ) → C(Field n, ℝ)
  | 0,_,_,F => F
  | j+1,W,hW,F =>
      mark n s j (coarseDensity (scaleIndex n j) s W)
        (coarseDensity_pos (scaleIndex n j) s W hW) (project (scaleIndex n j) s W hW F)

abbrev state (n : ℕ) (W : C(Field n, ℝ)) (hW : ∀ U, 0 < W U) : State :=
  WilsonKernelTransport.state volume W hW

/-- The finite Markov chain is an actual route of weighted-state maps. -/
def route (n : ℕ) (s : ℝ) : (j : ℕ) → (W : C(Field (scaleIndex n j), ℝ)) →
    (hW : ∀ U, 0 < W U) →
    Route Step (state (scaleIndex n j) W hW) (state n (density n s j W) (density_pos n s j W hW))
  | 0,_,_ => .refl _
  | j+1,W,hW => .cons
      (WilsonKernelTransport.step volume volume (kernel (scaleIndex n j) s) W hW)
      (route n s j (coarseDensity (scaleIndex n j) s W) (coarseDensity_pos (scaleIndex n j) s W hW))

theorem action_route (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field (scaleIndex n j), ℝ)),
    action (route n s j W hW) F = mark n s j W hW F := by
  intro j
  induction j with
  | zero => intro W hW F; rfl
  | succ j ih =>
    intro W hW F
    exact ih _ (coarseDensity_pos (scaleIndex n j) s W hW) (project (scaleIndex n j) s W hW F)

theorem expectation_mark (n j : ℕ) (s : ℝ) (W : C(Field (scaleIndex n j), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field (scaleIndex n j), ℝ)) :
    expectation volume (density n s j W) (mark n s j W hW F) = expectation volume W F := by
  rw [← action_route]
  exact expectation_action (route n s j W hW) F

theorem partition_density (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ)),
    (∫ V, density n s j W V) = ∫ U, W U := by
  intro j
  induction j with
  | zero => intro W; rfl
  | succ j ih => intro W; exact (ih _).trans (partition_coarse _ _ _)

/-- The average of the absolute conditional covariance at each actual step. -/
def absoluteContribution (n : ℕ) (s : ℝ) : (j : ℕ) →
    (W : C(Field (scaleIndex n j), ℝ)) → (∀ U, 0 < W U) →
    C(Field (scaleIndex n j), ℝ) → C(Field (scaleIndex n j), ℝ) → Fin j → ℝ
  | 0,_,_,_,_ => Fin.elim0
  | j+1,W,hW,F,G =>
      let V := coarseDensity (scaleIndex n j) s W
      let hV := coarseDensity_pos (scaleIndex n j) s W hW
      let P := project (scaleIndex n j) s W hW
      Fin.cases (expectation volume V |P (F*G)-P F*P G|)
        (absoluteContribution n s j V hV (P F) (P G))

def contribution (n : ℕ) (s : ℝ) : (j : ℕ) →
    (W : C(Field (scaleIndex n j), ℝ)) → (∀ U, 0 < W U) →
    C(Field (scaleIndex n j), ℝ) → C(Field (scaleIndex n j), ℝ) → Fin j → ℝ
  | 0,_,_,_,_ => Fin.elim0
  | j+1,W,hW,F,G =>
      let V := coarseDensity (scaleIndex n j) s W
      let hV := coarseDensity_pos (scaleIndex n j) s W hW
      let P := project (scaleIndex n j) s W hW
      Fin.cases (expectation volume V (P (F*G)-P F*P G))
        (contribution n s j V hV (P F) (P G))

theorem covariance_ledger (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ))
    (hW : ∀ U, 0 < W U) (F G : C(Field (scaleIndex n j), ℝ)),
    covariance volume W F G =
      covariance volume (density n s j W) (mark n s j W hW F) (mark n s j W hW G) +
        ∑ i, contribution n s j W hW F G i := by
  intro j
  induction j with
  | zero => intro W hW F G; simp only [density,mark,Finset.univ_eq_empty,Finset.sum_empty,add_zero]; rfl
  | succ j ih =>
    intro W hW F G
    let V := coarseDensity (scaleIndex n j) s W
    let hV := coarseDensity_pos (scaleIndex n j) s W hW
    let P := project (scaleIndex n j) s W hW
    have hs : covariance volume W F G = covariance volume V (P F) (P G) +
        expectation volume V (P (F*G)-P F*P G) :=
      SU2WilsonAveragedBlock.covariance_tower (scaleIndex n j) s W hW F G
    rw [hs,ih V hV (P F) (P G)]
    simp only [density,mark,contribution,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
    ring

/-- The constant precedes depth and every generated conditional law. -/
theorem sum_absoluteContribution_le (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ))
    (hW : ∀ U, 0 < W U) (F G : C(Field (scaleIndex n j), ℝ)),
    ∑ i, absoluteContribution n s j W hW F G i ≤
      (covariance volume W F F + covariance volume W G G)/2 := by
  intro j
  induction j with
  | zero =>
    intro W hW F G
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact div_nonneg (add_nonneg (covariance_self_nonneg volume W F hW)
      (covariance_self_nonneg volume W G hW)) (by norm_num)
  | succ j ih =>
    intro W hW F G
    let V := coarseDensity (scaleIndex n j) s W
    let hV := coarseDensity_pos (scaleIndex n j) s W hW
    let P := project (scaleIndex n j) s W hW
    have hi := ih V hV (P F) (P G)
    have hs := WilsonKernelTransport.averaged_abs_remainder_le_variances volume volume
      (kernel (scaleIndex n j) s) W hW F G
    have hf := SU2WilsonAveragedBlock.covariance_tower (scaleIndex n j) s W hW F F
    have hg := SU2WilsonAveragedBlock.covariance_tower (scaleIndex n j) s W hW G G
    change expectation volume V |P (F*G)-P F*P G| ≤
      (expectation volume V (P (F*F)-P F*P F) + expectation volume V (P (G*G)-P G*P G))/2 at hs
    change covariance volume W F F = covariance volume V (P F) (P F) +
      expectation volume V (P (F*F)-P F*P F) at hf
    change covariance volume W G G = covariance volume V (P G) (P G) +
      expectation volume V (P (G*G)-P G*P G) at hg
    simp only [absoluteContribution,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
    change expectation volume V |P (F*G)-P F*P G| +
      ∑ i, absoluteContribution n s j V hV (P F) (P G) i ≤ _
    linarith

/-- Original physical plaquettes retain the original Wilson moment budget.
This assertion is nonspatial and includes the additional blocking noise. -/
theorem sum_absoluteContribution_physicalPlaquettes_le (n j : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (scaleIndex n (j+1))) :
    ∑ i, absoluteContribution n (α*β) (j+1) (wilsonDensity (scaleIndex n j) β)
      (wilsonDensity_pos _ β) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p)
        (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q) i ≤
      2 * Real.exp SU2WilsonAssembly.Periodic.partitionCost /
        SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale^2 := by
  dsimp only [scaleIndex] at p q ⊢
  apply (sum_absoluteContribution_le n (α*β) (j+1) _ _ _ _).trans
  have hp := SU2WilsonAssembly.ScaleTwo.covariance_physicalPlaquette_self_le
    (scaleIndex n j) hβ p
  have hq := SU2WilsonAssembly.ScaleTwo.covariance_physicalPlaquette_self_le
    (scaleIndex n j) hβ q
  change covariance volume (wilsonDensity (scaleIndex n j) β)
    (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p)
    (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p) ≤ _ at hp
  change covariance volume (wilsonDensity (scaleIndex n j) β)
    (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q)
    (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q) ≤ _ at hq
  calc
    _ ≤ (2 * Real.exp SU2WilsonAssembly.Periodic.partitionCost /
          SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale^2 +
        2 * Real.exp SU2WilsonAssembly.Periodic.partitionCost /
          SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale^2)/2 :=
      div_le_div_of_nonneg_right (add_le_add hp hq) (by norm_num : (0:ℝ) ≤ 2)
    _ = _ := by ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain
