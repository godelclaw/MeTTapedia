import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPosterior
import Mettapedia.QuantumTheory.YangMills.WilsonPersistentDefect

/-!
# Excess effective action in the moving regions

The excess compares the current field with the best replacement on
the internal links, with exactly the same exterior. It uses the actual
generated density including all normalizations. This test is invariant
under gauge transformations. A high plaquette alone need not give a
large excess, since the exterior can constrain the replacement.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open WilsonPinnedIntegral (pin pinMap)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {β : ℝ} {r : Schedule}

theorem best_pos (P : Set (Box n)) {W : C(Config n,ℝ)} (hw : ∀ U, 0 < W U) (v : Config n) :
    0 < best P W v :=
  (hw v).trans_le (best_lower P W (fun _ _ => rfl))

theorem mass_le_best (P : Set (Box n)) (W : C(Config n,ℝ)) (v : Config n) :
    mass P W v ≤ best P W v := by
  rw [← mass_best P W v]
  exact mass_mono P (fun _ => best_lower _ _ (fun _ _ => rfl)) v

theorem best_gauge (P : Set (Box n)) (g : Box n → SU2) (v : Config n) :
    best P (evolve β n r) (gauge (unit n) g v) = best P (evolve β n r) v := by
  have he (f : Box n → SU2) (V : Config n) :
      best P (evolve β n r) V ≤ best P (evolve β n r) (gauge (unit n) f V) := by
    refine best_le P (fun U => (evolve_pos β n r U).le) _
      (best_pos P (evolve_pos β n r) _).le ?_
    intro U hu
    rw [← evolve_gauge β n r f U]
    apply best_lower
    intro l hl
    simp only [CenteredWords.gauge,hu l hl]
  have hi : gauge (unit n) g⁻¹ (gauge (unit n) g v) = v := by
    funext l
    simp only [CenteredWords.gauge,Pi.inv_apply]
    group
  exact le_antisymm ((he g⁻¹ _).trans_eq (congrArg (best P (evolve β n r)) hi)) (he g v)

def excess (β : ℝ) (r : Schedule) (P : Set (Box n)) : C(Config n,ℝ) :=
  ⟨fun U => Real.log (best P (evolve β n r) U) - Real.log (evolve β n r U),
    ((best P (evolve β n r)).continuous.log (fun U => (best_pos P (evolve_pos β n r) U).ne')).sub
      ((evolve β n r).continuous.log (fun U => (evolve_pos β n r U).ne'))⟩

theorem excess_gauge (P : Set (Box n)) (g : Box n → SU2) (v : Config n) :
    excess β r P (gauge (unit n) g v) = excess β r P v := by
  simp only [excess,ContinuousMap.coe_mk,best_gauge,evolve_gauge]

theorem replacement (P : Set (Box n)) {U V : Config n} (hu : Agree P V U) :
    Real.log (evolve β n r V) - Real.log (evolve β n r U) ≤ excess β r P U :=
  sub_le_sub (Real.log_le_log (evolve_pos β n r V) (best_lower P _ hu)) le_rfl

theorem initial {U V : Config n} {P : Set (Box n)} (hu : Agree P V U) :
    β * (action (unit n) U - action (unit n) V) ≤ excess β [] P U := by
  have hh := replacement (β := β) (r := []) P hu
  simp only [evolve,wilson,ContinuousMap.coe_mk,Real.log_exp] at hh
  linarith

theorem full_mass (P : Set (Box n)) (U : Config n) :
    evolve β n r U * Real.exp (excess β r P U) = best P (evolve β n r) U := by
  simp only [excess,ContinuousMap.coe_mk,Real.exp_sub,
    Real.exp_log (evolve_pos β n _ _),Real.exp_log (best_pos P (evolve_pos β n r) U)]
  exact mul_div_cancel₀ _ (evolve_pos _ _ _ _).ne'

theorem excess_le (R : ℕ) (z : Box n) (h : 0 ≤ precision β r) (U : Config n) :
    Real.exp (excess β r (region R z) U - price R (precision β r)) ≤
      reciprocal (region R z) (evolve β n r) (evolve_pos β n r) U := by
  change _ ≤ mass _ _ _ / _
  rw [le_div_iff₀ (evolve_pos β n r U), Real.exp_sub, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _),mul_comm _ (evolve β n r U), full_mass,mul_comm (mass _ _ U)]
  exact region_peak r h R z U

/-- At every prescribed exterior the normalized mass of the upper
tail is at most the exponential of the price minus the threshold. -/
theorem conditional_tail (R : ℕ) (z : Box n) (h : 0 ≤ precision β r) (e : ℝ) (v : Config n) :
    let P := region R z
    let W := evolve β n r
    event P W {U | e ≤ excess β r P U} v / mass P W v ≤
      Real.exp (price R (precision β r) - e) := by
  let P := region R z
  let W := evolve β n r
  let F := (pin (kept P) v) ⁻¹' {U | e ≤ excess β r P U}
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  have he : MeasurableSet F := (measurableSet_le measurable_const
    (excess β r P).continuous.measurable).preimage hc.measurable
  have hm := mass_pos (evolve_pos β n r) P v
  apply (div_le_iff₀ hm).mpr
  let a := Real.exp (price R (precision β r) - e) * mass P W v
  have hu : (∫ _ : Config n, a) = a := by simp
  refine le_trans ?_ hu.le
  refine (setIntegral_mono_on (integrable_continuous_fun _ (W.continuous.comp hc)).integrableOn
    (integrable_const a).integrableOn he ?_).trans
    (setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ =>
      (mul_pos (Real.exp_pos _) hm).le))
  intro V hv
  let U := pin (kept P) v V
  change e ≤ excess β r P U at hv
  change W U ≤ a
  unfold a
  rw [Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) (evolve_pos β n r U).le).trans ?_
  rw [full_mass,best_local P _ (pin_agree P v V)]
  exact region_peak r h R z v

/-- Continuous marking of the upper tail. Above the threshold plus
log two the entire original density is retained. -/
def seed (β : ℝ) (r : Schedule) (P : Set (Box n)) (e : ℝ) : C(Config n,ℝ) :=
  let W := evolve β n r
  W ⊓ ((Real.exp (-e) • best P W - W) ⊔ 0)

theorem seed_bounds (P : Set (Box n)) (e : ℝ) (U : Config n) :
    0 ≤ seed β r P e U ∧ seed β r P e U ≤ evolve β n r U := by
  simp only [seed,ContinuousMap.inf_apply,ContinuousMap.sup_apply,ContinuousMap.zero_apply]
  exact ⟨le_inf (evolve_pos β _ _ _).le le_sup_right,inf_le_left⟩

theorem seed_pos (P : Set (Box n)) (e : ℝ) (U : Config n) :
    0 < seed β r P e U ↔ e < excess β r P U := by
  have he := evolve_pos β n r U
  have hp := best_pos P (evolve_pos β n r) U
  simp only [seed,ContinuousMap.inf_apply,ContinuousMap.sup_apply,ContinuousMap.zero_apply,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,lt_inf_iff,he,true_and,
    lt_sup_iff,lt_self_iff_false,or_false,sub_pos]
  rw [← Real.log_lt_log_iff he (mul_pos (Real.exp_pos _) hp),Real.log_mul
    (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  simp only [excess,ContinuousMap.coe_mk]
  constructor <;> intro hh <;> linarith

theorem seed_full (P : Set (Box n)) {e : ℝ} (U : Config n)
    (h : e + Real.log 2 ≤ excess β r P U) :
    seed β r P e U = evolve β n r U := by
  simp only [seed,ContinuousMap.inf_apply,ContinuousMap.sup_apply,ContinuousMap.zero_apply,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
  apply inf_eq_left.mpr
  apply le_sup_of_le_left
  rw [le_sub_iff_add_le,←two_mul, ← full_mass,← mul_assoc,mul_comm (Real.exp (-e))]
  rw [mul_assoc, ← Real.exp_add, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (evolve_pos β n r U).le
  exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp (by linarith)

theorem seed_window (R : ℕ) (z : Box n) (h : 0 ≤ precision β r) (e t : ℝ) :
    let P := region R z
    Window β r (Real.exp (price R (precision β r) - e)) t R n [] z
      (seed β r P e) {U | e < excess β r P U} := by
  have he := Window.entry (β := β) (r₀ := r) (a := Real.exp (price R (precision β r) - e))
    (t := t) (R := R) z (seed β r (region R z) e)
    (fun U => (seed_bounds _ _ _).1) (fun v => ?_)
  · simp only [seed_pos] at he
    exact he
  let P := region R z
  let W := evolve β n r
  have hb (U) : seed β r P e U ≤ (Real.exp (-e) • best P W) U := by
    refine le_trans inf_le_right (sup_le (sub_le_self _ (evolve_pos β n r U).le) ?_)
    exact (mul_pos (Real.exp_pos _) (best_pos P (evolve_pos β n r) _)).le
  refine (mass_mono _ hb v).trans ?_
  rw [mass_smul,mass_best,sub_eq_neg_add,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (region_peak r h R z v) (Real.exp_pos _).le

abbrev sides (m : ℕ) := fun _ : Axis => m+3

/-- An actual nonzero seed at every initial side at least three. -/
theorem seed_flip (m R : ℕ) {e : ℝ} (h : e < 12*β) :
    0 < seed β [] (region R (0 : Box (sides m))) e (WilsonPersistentDefect.flip m) := by
  let P := region R (0 : Box (sides m))
  have he : Agree P 1 (WilsonPersistentDefect.flip m) := by
    rintro ⟨x,i⟩ hh
    have hn : x ≠ 0 := by
      intro hx
      exact hh (Or.inl (show x ∈ P from hx.symm ▸
        Mettapedia.Combinatorics.PolymerGas.CoverBox.center R _))
    simp [WilsonPersistentDefect.flip,hn]
  have h0 : action (unit (sides m)) (1 : Config (sides m)) = 0 := by
    have hz : SU2WilsonBlockIntegration.potential (1:SU2) = 0 := by
      have hh := SU2WilsonCoordinates.norm_quaternion_sub_one_sq (1:SU2)
      simp at hh
      linarith
    simp [action,planeCost,face,CenteredWords.read,hz]
  have hc : action (unit (sides m)) (WilsonPersistentDefect.flip m) = 12 :=
    (cube_action m _).trans (WilsonPersistentDefect.action m)
  rw [seed_pos]
  have hh := initial (β := β) he
  rw [hc,h0] at hh
  exact lt_of_lt_of_le (by linarith only [h]) hh

/-- Conditioning on the full output costs its actual local excess and
one terminal peak factor. The earlier contributions to the sum are
the reciprocal conditional densities, each dominating the exponential
of the corresponding excess minus its own price. -/
theorem conditional_excess {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (β : ℝ) (r₀ : Schedule) (R : ℕ) (r : Schedule)
    (z : Box (periods n ((k,s)::r))) (v : Config n) :
    let P := region R (tip n ((k,s)::r) z)
    response β r₀ R n ((k,s)::r) z v ≤
      ((k,s)::r).length * Real.exp (price R s + excess β (((k,s)::r) ++ r₀) P v) := by
  let W := evolve β n (((k,s)::r) ++ r₀)
  let P := region R (tip n ((k,s)::r) z)
  refine (conditional_sum β r₀ R hs r z v).trans ?_
  rw [Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (evolve_pos β _ _ v), mul_comm, full_mass]
  exact mass_le_best P W v

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
