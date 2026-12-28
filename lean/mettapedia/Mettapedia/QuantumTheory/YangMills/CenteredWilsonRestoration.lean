import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak
import Mettapedia.Combinatorics.PolymerGas.Exclusion

/-!
# Signed restorations integrated against the centered Wilson law

Use the unrestricted signed sum only after peeling all obstacles.
Each reachable leaf can use its own repair, changing links incident
to a set of vertices. The repair need not be a measurable function of
the original field. An exterior source pays its ordinary expectation
under the true law, together with a peak price per incident link.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors
open SU2WilsonAveragedClassical (kernelCorrection_nonneg)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Mettapedia.Combinatorics.PolymerGas (CoverGas)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {β : ℝ}

/-- Unions of exceptional regions need no shape assumptions. -/
theorem incident_card (A : Finset (Box n)) :
    #((kept (A : Set (Box n)))ᶜ) ≤ 8 * #A := by
  let L := A ×ˢ (univ : Finset Axis)
  let f (l : Box n × Axis) := (l.1 - unit n l.2, l.2)
  have he : (kept (A : Set (Box n)))ᶜ ⊆ L ∪ L.image f := by
    rintro ⟨x,i⟩ h
    simp only [mem_compl, mem_kept, not_not, touches, mem_coe] at h
    rcases h with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨h, mem_univ _⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(x + unit n i,i),mem_product.mpr ⟨h,mem_univ _⟩, by simp [f]⟩)
  apply (card_le_card he).trans
  refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
  simp only [L, card_product, card_univ, Axis, Fintype.card_fin]
  omega

def incidentPrice (s : ℝ) : ℝ := 8 * (2 + 3 / 2 * log (1 + s))

/-- The factor F reads only the untouched exterior. The field U may be
chosen separately at each candidate leaf for the same original field V. -/
theorem restoration (r : Schedule) (h : 0 ≤ precision β r) (A : Finset (Box n))
    (F : C(Config n, ℝ)) (hf : ∀ U, 0 ≤ F U)
    (hlocal : ∀ U V, Agree (A : Set (Box n)) U V → F U = F V)
    {U V : Config n} (hu : Agree (A : Set (Box n)) U V) :
    F U * evolve β n r U ≤
      Real.exp (incidentPrice (precision β r) * #A) * mass (A : Set (Box n)) (F * evolve β n r) V := by
  have hm : mass (A : Set (Box n)) (F * evolve β n r) V = F U * mass (A : Set (Box n)) (evolve β n r) U := by
    rw [← mass_local _ _ hu, mass_apply, mass_apply]
    simp only [ContinuousMap.mul_apply, fun X => hlocal _ _ (pin_agree (A : Set (Box n)) U X)]
    exact integral_const_mul _ _
  have hx : (#((kept (A : Set (Box n)))ᶜ) : ℝ) * SU2WilsonAveragedClassical.kernelCorrection (precision β r)
      ≤ incidentPrice (precision β r) * #A := by
    have hc : (#((kept (A : Set (Box n)))ᶜ) : ℝ) ≤ 8 * (#A : ℝ) := by exact_mod_cast incident_card A
    refine le_trans (mul_le_mul hc (logarithmic h) (kernelCorrection_nonneg h) (by positivity)) ?_
    unfold incidentPrice
    exact le_of_eq (by ring)
  rw [hm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((evolved_peak r h (A : Set (Box n)) U).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (mass_pos (evolve_pos β n r) A U).le)) (hf U)

variable {ι L X K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A signed component expansion may vary with the measured field. At
each connected removal the restored field and even the set of sites
to be restored can vary with the history. No cost is charged for all
unobserved sites. The function d is the size of the marked numerator
before division by the Wilson partition function. -/
theorem integrated_response
    (r : Schedule) (h : 0 ≤ precision β r) (T : Finset ι)
    (A : ι → Finset (Box n)) (F : ι → C(Config n, ℝ)) (p q : ι → ℝ)
    (hf : ∀ i ∈ T, ∀ U, 0 ≤ F i U)
    (hlocal : ∀ i ∈ T, ∀ U V, Agree (A i : Set (Box n)) U V → F i U = F i V)
    (htilt : ∀ i ∈ T, (∫ U, F i U * evolve β n r U) ≤
      Real.exp (q i) * ∫ U, evolve β n r U)
    (d : Config n → ℝ) (hd : Integrable d)
    (data : ∀ V, ∃ (G : CoverGas L X K) (S : Finset L) (J : Finset K)
        (D : K → E) (cost : K → ℝ) (ε Z : ℝ), 0 < Z ∧ G.HitBound cost ε ∧
        (∑ c ∈ J, ‖D c‖ * Real.exp (-cost c) * Real.exp (ε * (G.foot c).card)) ≤ 1 ∧
        d V ≤ Z * ‖∑ c ∈ J, G.total (S \ G.tags c) (G.foot c) • D c‖ ∧
        ∀ c ∈ J, ∀ S' Y t, G.Reached cost (S \ G.tags c) (G.foot c) S' Y t →
          ∃ i ∈ T, ∃ U, Agree (A i : Set (Box n)) U V ∧
            Z * (Real.exp (t + cost c) * ‖G.total S' ∅‖) ≤
              Real.exp (p i) * (F i U * evolve β n r U)) :
    (∫ V, d V) ≤
      (∑ i ∈ T, Real.exp (p i + incidentPrice (precision β r) * #(A i) + q i)) *
        ∫ U, evolve β n r U := by
  let W := evolve β n r
  let k (i : ι) := incidentPrice (precision β r) * #(A i)
  let R (i : ι) (V : Config n) := Real.exp (p i + k i) * mass (A i : Set (Box n)) (F i * W) V
  have hp (i) (hi : i ∈ T) (V : Config n) : 0 ≤ R i V := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    rw [mass_apply]
    exact integral_nonneg fun U ↦ mul_nonneg (hf i hi _) (evolve_pos β n r _).le
  have hr (V : Config n) : d V ≤ ∑ i ∈ T, R i V := by
    obtain ⟨G, S, J, D, cost, ε, Z, hz, hit, root, hD, leaf⟩ := data V
    apply hD.trans
    rw [mul_comm, ← le_div_iff₀ hz]
    refine G.response_bound S J D (div_nonneg (sum_nonneg fun i hi ↦ hp i hi V) hz.le)
      hit root ?_
    intro c hc S' Y t hreach
    obtain ⟨i, hi, U, hu, hb⟩ := leaf c hc S' Y t hreach
    rw [le_div_iff₀ hz, mul_comm _ Z]
    refine hb.trans (le_trans ?_ (single_le_sum (f := fun i ↦ R i V)
      (fun i hi ↦ hp i hi V) hi))
    unfold R k
    rw [Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (restoration r h (A i) (F i)
      (hf i hi) (hlocal i hi) hu) (Real.exp_pos _).le
  have hi (i : ι) : Integrable (R i) :=
    (integrable_continuous_fun volume (mass (A i : Set (Box n)) (F i * W)).continuous).const_mul _
  refine (integral_mono hd (integrable_finsetSum T fun i _ ↦ hi i) hr).trans ?_
  rw [integral_finsetSum _ (fun i _ ↦ hi i), sum_mul]
  apply sum_le_sum
  intro i ht
  unfold R k
  rw [integral_const_mul, integral_mass, Real.exp_add _ (q i), mul_assoc]
  exact mul_le_mul_of_nonneg_left (htilt i ht) (Real.exp_pos _).le

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
