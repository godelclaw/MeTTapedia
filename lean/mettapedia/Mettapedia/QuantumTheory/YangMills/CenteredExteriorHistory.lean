import Mettapedia.QuantumTheory.YangMills.CenteredExteriorSource
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonMoments

/-!
# Curvature of a measured exterior along a Wilson history

Pull the removed set back to whole cells, starting from any terminal
set. Compare the actual exterior density, with all earlier savings
inserted, to a second evolution started with a local source and with
reduced precision solely on the tested exterior links.

The density comparison holds on all positive rectangular periods.
The integrated bound uses the Wilson source estimate on an even cube.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Test

open CenteredConnectors CenteredWords SU2CenteredBlock SU2CenteredBlock.Exterior
open SU2WilsonAveragedKernel (rho rho_pos integral_rho)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonAssembly.Periodic (partitionCost)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

theorem update_partition (s : Box n × Axis → ℝ) (W : C(Config (dilate k n), ℝ)) :
    (∫ V, update s 1 W V) = ∫ U, W U := by
  let R := restricted k n s univ
  have he (U) : (∫ V, R (V,U)) = 1 := by
    let f (i : Box n × Axis) (v : SU2WilsonBlockPilot.SU2) :=
      rho (s i) ((rectangle k n).center U i) v
    change (∫ V : Config n, ∏ i, f i (V i)) = 1
    rw [volume_pi,
      integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2WilsonBlockPilot.SU2))]
    simp [f, integral_rho]
  change (∫ V, ∫ U, W U * (1:ℝ) * R (V,U)) = _
  have hc : Continuous (fun z : Pair k n => W z.2 * (1:ℝ) * R z) := by fun_prop
  rw [integral_integral_swap (integrable_continuous_fun _ hc)]
  simp_rw [integral_const_mul,he,mul_one]

def testLinks (H : Finset (Box n)) (B : Set (Box n)) := tollLinks H ∩ Exterior.kept B

def initial (k : ℕ) (β t : ℝ) (H : Finset (Box n)) (B : Set (Box n)) :=
  wilson (unit n) β * (⟨fun U => Real.exp (t * observedBudget k (scales k) (Exterior.kept B) H U),
    by fun_prop⟩ : C(Config n, ℝ))

def collected (k : ℕ) (β t : ℝ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Finset (Box n) → Set (Box n) →
      List ℝ → C(Config n, ℝ)
  | n, _, _, _, [] => wilson (unit n) β
  | n, _, H, B, s::r =>
    update (fun _ => s) (reward k 4 (scales k) t (parent k n ⁻¹' B) (parents k H))
      (collected k β t (dilate k n) (parents k H) (parent k n ⁻¹' B) r)

def softened (k : ℕ) (β t : ℝ) (a : ℝ → ℝ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Finset (Box n) → Set (Box n) →
      List ℝ → C(Config n, ℝ)
  | _, _, H, B, [] => initial k β t H B
  | n, _, H, B, s::r =>
    update (reduced (testLinks H B) (fun _ => s) (fun _ => a s)) 1
      (softened k β t a (dilate k n) (parents k H) (parent k n ⁻¹' B) r)

def totalPrice (k : ℕ) (a : ℝ → ℝ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Finset (Box n) → Set (Box n) → List ℝ → ℝ
  | _, _, _, _, [] => 0
  | n, _, H, B, s::r => totalPrice k a (dilate k n) (parents k H) (parent k n ⁻¹' B) r +
      price (testLinks H B) (fun _ => a s)

variable (β : ℝ) {t : ℝ} (a : ℝ → ℝ) (H : Finset (Box n)) (B : Set (Box n)) (r : List ℝ)

theorem collected_ge (k : ℕ) (ht : 0 ≤ t) (V : Config n) :
    evolve β n (schedule k r) V ≤ collected k β t n H B r V := by
  induction r generalizing n with
  | nil => exact le_rfl
  | cons s r ih =>
    let W := evolve β (dilate k n) (schedule k r)
    let Z := collected k β t (dilate k n) (parents k H) (parent k n ⁻¹' B) r
    change (rectangle k n).output s W V ≤ _
    rw [← update_one,collected,update_apply,update_apply]
    apply integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop))
    intro U
    have hh : W U ≤ Z U := ih _ _ U
    have hn : 0 ≤ W U := (evolve_pos _ _ _ _).le
    simp only [ContinuousMap.one_apply,mul_one]
    refine mul_le_mul_of_nonneg_right (hh.trans ?_) (prod_nonneg fun _ _ => (rho_pos _ _ _).le)
    exact le_mul_of_one_le_right (hn.trans hh) (Real.one_le_exp
      (mul_nonneg ht (observedCredit_nn _ _ _ _ _ _)))

theorem compare_history (hk : 1 ≤ k) (ht : 0 ≤ t)
    (hs : ∀ s ∈ r, 0 ≤ s ∧ 0 < a s ∧ a s ≤ 1 ∧ t*noisePrice k ≤ (1-a s)*s/2) (V : Config n) :
    Real.exp (t * observedBudget k (scales k) (Exterior.kept B) H V) *
      mass B (collected k β t n H B r) V ≤
    Real.exp (totalPrice k a n H B r) * mass B (softened k β t a n H B r) V := by
  induction r generalizing n with
  | nil =>
    rw [softened,collected,totalPrice,Real.exp_zero,one_mul,mass,initial,mass,
      WilsonPinnedIntegral.average_mul_of_local]
    · exact (mul_comm _ _).le
    · intro U W he
      exact congrArg (fun z => Real.exp (t*z))
        (observedBudget_local _ _ U H (W := W) he k)
  | cons s r ih =>
    let O := parent k n ⁻¹' B
    have hh := transfer (k := k) (t := t) (s := fun _ => s) (a := fun _ => a s)
      (A := 1) H (parents k H) hk (scales_small k) (follows_self _) (scales_radius hk)
      (parents_include k H) (show Set.MapsTo (parent k n) O B from fun _ h => h)
      ht (fun _ _ => hs _ List.mem_cons_self) (fun _ _ _ _ _ _ => rfl)
      (fun _ => zero_le_one)
      (fun U => (mass_pos (fun W => (evolve_pos β _ (schedule k r) W).trans_le
        (collected_ge β (parents k H) O r k ht W)) O U).le)
      (ih (parents k H) O (fun y hy => hs y (List.mem_cons_of_mem _ hy))) V
    rw [one_mul] at hh
    rw [collected,softened,totalPrice]
    exact hh

theorem softened_mass (k : ℕ) (ht : 0 ≤ t) :
    (∫ V, softened k β t a n H B r V) ≤
      moment k (scales k) t (roots k n H r) (wilson (unit (periods n (schedule k r))) β) := by
  induction r generalizing n with
  | nil =>
    rw [softened,roots]
    change (∫ V, initial k β t H B V) ≤ moment k (scales k) t H (wilson (unit n) β)
    apply integral_mono (integrable_continuous_fun _ (initial k β t H B).continuous)
      (integrable_continuous_fun _ (by fun_prop))
    intro U
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (observedBudget_le (scales k) _ U H (W := U) (fun _ _ => rfl) k) ht))
        (Real.exp_pos _).le
  | cons s r ih =>
    rw [softened,update_partition,roots]
    exact ih _ _

/-- The sum of the prices counts the observed links in the successive
stencils. The initial term can still grow with the full set of fine
ancestors. -/
theorem exterior_moment (hk : 1 ≤ k) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : 32768*t ≤ β)
    (hs : ∀ s ∈ r, 0 ≤ s ∧ 0 < a s ∧ a s ≤ 1 ∧ t*noisePrice k ≤ (1-a s)*s/2)
    (he : ∃ m, periods n (schedule k r) = evenPeriods m) :
    (∫ V, Real.exp (t * observedBudget k (scales k) (Exterior.kept B) H V) *
      mass B (collected k β t n H B r) V) ≤
    Real.exp (totalPrice k a n H B r + (roots k n H r).card * 6 * partitionCost) *
       ∫ V, evolve β n (schedule k r) V := by
  refine (integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
    (compare_history β a H B r hk ht hs)).trans ?_
  rw [integral_const_mul,integral_mass,Real.exp_add,mul_assoc,evolve_partition]
  exact mul_le_mul_of_nonneg_left ((softened_mass β a H B r k ht).trans
    (wilson_source hβ ht ht' (roots k n H r) k he)) (Real.exp_pos _).le

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Test
