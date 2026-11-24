/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.ActiveConnections
import Mettapedia.QuantumTheory.YangMills.WilsonCollarNormalization

/-!
# Connection probabilities for the full Wilson history

Under the exact regional law, two independent samples determine a union
of failed root charts. The auxiliary flags attach to this pair law by a
finite product kernel. Paths traverse active roots and flags, and the
row bound counts a flag step only with its return to an active root.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonReplicaPaths

open Mettapedia.ProbabilityTheory.FiniteWitnesses
open StrongCouplingCrossing (Link Plaquette exponentialVolumeBound)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPressure (noiseMultiplicity noiseMultiplicity_pos)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins volumeBound_pos)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedRegional (regionLaw regionLaw_probability collar)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates (chartBall measurableSet_chartBall)
open WilsonCollarNormalization (chartTail regionLaw_chart_failure_pattern)
open WilsonHistoryCollarConcentration
  (curvedNoiseSourceRate curvedNoiseSourceRate_pos curvedShellBudget)

section Geometry

variable {n j : ℕ} (I : Finset (NoiseIndex n j))

def rootBall (l : Link 4 n) (s : ℝ) : Finset I :=
  univ.filter fun i => dist l (origin n j i.val) ≤ s

@[simp] lemma mem_rootBall (l : Link 4 n) (s : ℝ) (i : I) :
    i ∈ rootBall I l s ↔ dist l (origin n j i.val) ≤ s := by simp [rootBall]

/-- Exact multiplicity of history roots times a uniform torus volume
bound. This is independent of the torus side and the free set. -/
def volumeFactor (ε : ℝ) (j : ℕ) : ℝ := (noiseMultiplicity j : ℝ)*exponentialVolumeBound 4 ε

theorem volumeFactor_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < volumeFactor ε j :=
  mul_pos (by exact_mod_cast noiseMultiplicity_pos j) (volumeBound_pos hε)

theorem volumeFactor_nonneg {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 ≤ volumeFactor ε j :=
  (volumeFactor_pos hε j).le

theorem sum_exp_rootBall_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (l : Link 4 n) (s : ℝ) :
    (∑ i ∈ rootBall I l s, Real.exp (δ*dist l (origin n j i.val))) ≤
      volumeFactor ε j * Real.exp ((ε+δ)*s) := by
  have hl (i : I) (hi : i ∈ rootBall I l s) :
      Real.exp (δ*dist l (origin n j i.val)) ≤
        Real.exp ((ε+δ)*s)*Real.exp (-ε*dist l (origin n j i.val)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left ((mem_rootBall I l s i).mp hi) (add_nonneg hε.le hδ)
    linarith only [he, show (ε+δ)*dist l (origin n j i.val) =
      ε*dist l (origin n j i.val)+δ*dist l (origin n j i.val) by ring]
  calc
    _ ≤ ∑ i ∈ rootBall I l s, Real.exp ((ε+δ)*s)*Real.exp (-ε*dist l (origin n j i.val)) :=
      sum_le_sum hl
    _ ≤ ∑ i : I, Real.exp ((ε+δ)*s)*Real.exp (-ε*dist l (origin n j i.val)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = Real.exp ((ε+δ)*s) * ∑ i ∈ I, Real.exp (-ε*dist l (origin n j i)) := by
      rw [← Finset.mul_sum,
        Finset.sum_coe_sort I (fun i => Real.exp (-ε*dist l (origin n j i)))]
    _ ≤ Real.exp ((ε+δ)*s) * volumeFactor ε j := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => Real.exp_nonneg _)).trans (sum_exp_origins hε n j l)
    _ = _ := mul_comm _ _

theorem card_rootBall_le {ε : ℝ} (hε : 0 < ε) (l : Link 4 n) (s : ℝ) :
    ((rootBall I l s).card : ℝ) ≤ volumeFactor ε j * Real.exp (ε*s) := by
  simpa only [zero_mul, Real.exp_zero, add_zero, sum_const, nsmul_eq_mul, mul_one] using
    sum_exp_rootBall_le I hε (show (0:ℝ) ≤ 0 from le_rfl) l s

def shortGraph : SimpleGraph I where
  Adj x y := x ≠ y ∧ dist (origin n j x.val) (origin n j y.val) ≤ 12
  symm := ⟨fun _ _ h => ⟨h.1.symm, (dist_comm _ _).le.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Flag (R : ℕ) := I × Fin R

def flagSupport {R : ℕ} (a : Flag I R) : Finset I :=
  rootBall I (origin n j a.1.val) ((a.2.val : ℝ)+4)

def position (R : ℕ) : I ⊕ Flag I R → Link 4 n :=
  Sum.elim (fun x => origin n j x.val) (fun a => origin n j a.1.val)

/-- With spatial rate `η/4`, the ball count uses rate `η/8`. -/
def flagBound (η β K : ℝ) (j s : ℕ) : ℝ :=
  4*β^2*K*volumeFactor (η/8) j*Real.exp (-(7*η/8)*(s : ℝ))

theorem flagBound_nonneg {η β K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (j s : ℕ) :
    0 ≤ flagBound η β K j s := by
  unfold flagBound
  positivity [volumeFactor_nonneg (show 0 < η/8 by positivity) j]

/-- A root-to-root step either is short or traverses a flag. The latter
term includes both incidences of the flag. -/
def stepBudget (η K : ℝ) (j : ℕ) : ℝ :=
  volumeFactor (η/8) j*Real.exp (9*η/2) +
    (4*K*(volumeFactor (η/8) j)^3*Real.exp (3*η))/(1-Real.exp (-η/8))

theorem stepBudget_nonneg {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (j : ℕ) :
    0 ≤ stepBudget η K j := by
  have hp := volumeFactor_nonneg (show 0 < η/8 by positivity) j
  have hd : 0 < 1-Real.exp (-η/8) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold stepBudget
  positivity

private theorem sum_exp_radii_le {η : ℝ} (hη : 0 < η) (R : ℕ) :
    (∑ s : Fin R, Real.exp (-η*(s.val : ℝ))) ≤ 1/(1-Real.exp (-η)) := by
  let q := Real.exp (-η)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he (s : Fin R) : Real.exp (-η*(s.val : ℝ)) = q^s.val := by
    rw [mul_comm, Real.exp_nat_mul]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  have h := geom_sum_mul q R
  nlinarith only [h, pow_nonneg (Real.exp_nonneg (-η)) R]

/-- Enter a shell flag at one root and leave it along the given number
of arms. Charge the shell only once, including at a branching flag.
The excess of the shell exponent over all incidences gives the
geometric radius sum. -/
theorem flag_arms_row_le (R : ℕ) (x : I) (arms : ℕ)
    {ε δ ρ A : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hgap : 0 < ρ - ((arms+1 : ℕ) : ℝ)*(ε+δ)) :
    (∑ a : Flag I R, if x ∈ flagSupport I a then
      Real.exp (δ*dist (origin n j x.val) (origin n j a.1.val)) *
        (A*Real.exp (-ρ*(a.2.val : ℝ))) *
        (∑ y ∈ flagSupport I a, Real.exp (δ*dist (origin n j a.1.val) (origin n j y.val)))^arms
        else 0) ≤
    A*(volumeFactor ε j)^(arms+1)*Real.exp (4*((arms+1 : ℕ) : ℝ)*(ε+δ)) /
      (1-Real.exp (-(ρ-((arms+1 : ℕ) : ℝ)*(ε+δ)))) := by
  let M := volumeFactor ε j
  let gap := ρ - ((arms+1 : ℕ) : ℝ)*(ε+δ)
  let U (s : Fin R) := M*Real.exp ((ε+δ)*((s.val : ℝ)+4))
  let W := A*M^(arms+1)*Real.exp (4*((arms+1 : ℕ) : ℝ)*(ε+δ))
  have hM := volumeFactor_nonneg hε j
  have hU (s : Fin R) : 0 ≤ U s := mul_nonneg hM (Real.exp_nonneg _)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hs (s : Fin R) :
      (∑ i : I, if x ∈ flagSupport I (i,s) then
        Real.exp (δ*dist (origin n j x.val) (origin n j i.val)) *
          (A*Real.exp (-ρ*(s.val : ℝ))) *
          (∑ y ∈ flagSupport I (i,s), Real.exp (δ*dist (origin n j i.val) (origin n j y.val)))^arms
          else 0) ≤ W*Real.exp (-gap*(s.val : ℝ)) := by
    let B := A*Real.exp (-ρ*(s.val : ℝ))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have he (i : I) : x ∈ flagSupport I (i,s) ↔
        i ∈ rootBall I (origin n j x.val) ((s.val : ℝ)+4) := by
      simp only [flagSupport, mem_rootBall]
      rw [dist_comm]
    simp_rw [he, ← Finset.sum_filter]
    rw [filter_mem_eq_inter, univ_inter]
    calc
      _ ≤ ∑ i ∈ rootBall I (origin n j x.val) ((s.val : ℝ)+4),
          Real.exp (δ*dist (origin n j x.val) (origin n j i.val))*B*(U s)^arms := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_nonneg _) hB)
        apply pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.exp_nonneg _)
        exact sum_exp_rootBall_le I hε hδ _ _
      _ ≤ U s*B*(U s)^arms := by
        rw [← sum_mul, ← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sum_exp_rootBall_le I hε hδ _ _) hB) (pow_nonneg (hU s) _)
      _ = W*Real.exp (-gap*(s.val : ℝ)) := by
        calc
          _ = B*(U s)^(arms+1) := by rw [pow_succ]; ring
          _ = _ := by
            have he :
                Real.exp (-ρ*(s.val : ℝ)) *
                    Real.exp (((arms+1 : ℕ) : ℝ)*((ε+δ)*((s.val : ℝ)+4))) =
                  Real.exp (4*((arms+1 : ℕ) : ℝ)*(ε+δ))*Real.exp (-gap*(s.val : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              dsimp only [gap]
              ring
            calc
              _ = A*M^(arms+1)*(Real.exp (-ρ*(s.val : ℝ)) *
                  Real.exp (((arms+1 : ℕ) : ℝ)*((ε+δ)*((s.val : ℝ)+4)))) := by
                dsimp only [B, U]
                rw [mul_pow, ← Real.exp_nat_mul]
                ring
              _ = _ := by rw [he]; dsimp [W]; ring
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := (univ : Finset I))]
  refine (sum_le_sum fun s _ => hs s).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_exp_radii_le hgap R) hW).trans_eq (by
    rw [div_eq_mul_one_div W])

/-- The weighted transition sum is uniform in the torus, free subset,
and the number of radii used by the finite telescoping expansion. -/
theorem step_row_le {η β K : ℝ} (hη : 0 < η) (hβ : 1 ≤ β) (hK : 0 ≤ K)
    (R : ℕ) (x : I) :
    (∑ y : (shortGraph I).neighborSet x,
      Real.exp ((η/4)*dist (origin n j x.val) (origin n j y.val.val))) +
    (∑ a : Flag I R, if x ∈ flagSupport I a then
      Real.exp ((η/4)*dist (origin n j x.val) (origin n j a.1.val))*flagBound η β K j a.2.val *
        (∑ y ∈ flagSupport I a, Real.exp ((η/4)*dist (origin n j a.1.val) (origin n j y.val)))
        else 0) ≤ β^2*stepBudget η K j := by
  let ε := η/8
  let δ := η/4
  let M := volumeFactor ε j
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hshort : (∑ y : (shortGraph I).neighborSet x,
      Real.exp (δ*dist (origin n j x.val) (origin n j y.val.val))) ≤ M*Real.exp (9*η/2) := by
    rw [sum_neighborSet (shortGraph I) x
      (fun y => Real.exp (δ*dist (origin n j x.val) (origin n j y.val))), ← Finset.sum_filter]
    have hsub : univ.filter ((shortGraph I).Adj x) ⊆ rootBall I (origin n j x.val) 12 := by
      intro y hy
      exact (mem_rootBall I _ _ _).mpr (mem_filter.mp hy).2.2
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.exp_nonneg _)).trans
    have he := sum_exp_rootBall_le I hε hδ (origin n j x.val) 12
    have hx : (ε+δ)*12 = 9*η/2 := by dsimp [ε,δ]; ring
    rwa [hx] at he
  have hrate : 7*η/8 - 2*(ε+δ) = η/8 := by dsimp [ε, δ]; ring
  have hsize : 4*2*(ε+δ) = 3*η := by dsimp [ε, δ]; ring
  have hgap : 0 < 7*η/8 - (((1+1 : ℕ) : ℝ))*(ε+δ) := by
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
    rw [hrate]
    positivity
  have hrow := flag_arms_row_le I R x 1 hε hδ
    (show 0 ≤ 4*β^2*K*M by positivity [volumeFactor_nonneg hε j]) hgap
  simp only [pow_one, Nat.reduceAdd, Nat.cast_ofNat, hsize, hrate] at hrow
  have hlong :
      (∑ a : Flag I R, if x ∈ flagSupport I a then
        Real.exp (δ*dist (origin n j x.val) (origin n j a.1.val))*flagBound η β K j a.2.val *
          (∑ y ∈ flagSupport I a, Real.exp (δ*dist (origin n j a.1.val) (origin n j y.val)))
          else 0) ≤ 4*β^2*K*M^3*Real.exp (3*η)/(1-Real.exp (-η/8)) := by
    convert hrow using 1
    · simp only [M, ε, flagBound]
    · dsimp only [M]
      ring
  apply (add_le_add hshort hlong).trans
  unfold stepBudget
  rw [mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (by positivity [volumeFactor_nonneg hε j])
      (by nlinarith only [hβ, sq_nonneg (β-1)])
  · exact le_of_eq (by dsimp only [M, ε]; ring)

end Geometry

section ThermalBudget

/-- A sufficient row threshold chosen before the torus and the exterior. -/
def connectionThreshold (α η K uV uP r : ℝ) (j : ℕ) : ℝ :=
  let τ := curvedNoiseSourceRate α j*(1-Real.cos r)
  let H := 2*curvedShellBudget α j uV uP+1
  max 1 (2*(H + Real.log (1+32*stepBudget η K j/τ^2))/τ)

theorem one_le_connectionThreshold (α η K uV uP r : ℝ) (j : ℕ) :
    1 ≤ connectionThreshold α η K uV uP r j := le_max_left _ _

/-- The thermal price dominates the polynomial cost of all flag radii. -/
theorem chartTail_budget_le_half {α β η K uV uP r : ℝ} (j : ℕ)
    (hα : 0 < α) (hη : 0 < η) (hK : 0 ≤ K) (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (hβ : connectionThreshold α η K uV uP r j ≤ β) :
    (2*chartTail α β j uV uP r)*(β^2*stepBudget η K j) ≤ 1/2 := by
  let τ := curvedNoiseSourceRate α j*(1-Real.cos r)
  let H := 2*curvedShellBudget α j uV uP+1
  let D := stepBudget η K j
  let L := 1+32*D/τ^2
  have hτ : 0 < τ := mul_pos (curvedNoiseSourceRate_pos hα j) (sub_pos.mpr (by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hrπ hr
    simpa only [Real.cos_zero] using hc))
  have hD : 0 ≤ D := stepBudget_nonneg hη hK j
  have hL : 0 < L := by dsimp [L]; positivity
  have hβ1 : 1 ≤ β := (one_le_connectionThreshold α η K uV uP r j).trans hβ
  have ht : 2*(H+Real.log L)/τ ≤ β := (le_max_right _ _).trans hβ
  have he : Real.exp (H-β*τ/2) ≤ 1/L := by
    rw [one_div, ← Real.exp_log hL, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [(div_le_iff₀ hτ).mp ht])
  have hx : 0 ≤ β*τ/2 := by positivity
  have hq : β^2*τ^2/8 ≤ Real.exp (β*τ/2) := by
    nlinarith only [hx, Real.quadratic_le_exp_of_nonneg hx]
  have hp : β^2*Real.exp (-(β*τ/2)) ≤ 8/τ^2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hτ 2)).mpr
    linarith only [hq]
  calc
    _ = (2*D)*(β^2*Real.exp (-(β*τ/2)))*Real.exp (H-β*τ/2) := by
      unfold chartTail
      rw [mul_assoc (2*D), mul_assoc (β^2), ← Real.exp_add]
      rw [show -(β*τ/2)+(H-β*τ/2) =
        2*curvedShellBudget α j uV uP+1-β*curvedNoiseSourceRate α j*(1-Real.cos r) by
          dsimp [H,τ]; ring]
      ring
    _ ≤ (2*D)*(8/τ^2)*(1/L) := by gcongr
    _ ≤ 1/2 := by
      rw [← div_eq_mul_one_div]
      apply (div_le_iff₀ hL).mpr
      dsimp [L]
      ring_nf
      linarith

end ThermalBudget

section ReplicaLaw

variable {n j : ℕ} (I : Finset (NoiseIndex n j))

def failedRoots (r : ℝ) (u : I → SU2) : Finset I :=
  univ.filter fun i => u i ∉ chartBall r

@[simp] theorem mem_failedRoots (r : ℝ) (u : I → SU2) (i : I) :
    i ∈ failedRoots I r u ↔ u i ∉ chartBall r := by simp [failedRoots]

theorem measurable_failedRoots {r : ℝ} (hrπ : r ≤ Real.pi) :
    Measurable (failedRoots I r) := by
  apply measurable_to_countable'
  intro S
  have hEq : {u : I → SU2 | failedRoots I r u = S} =
      ⋂ i : I, if i ∈ S then {u : I → SU2 | u i ∉ chartBall r} else {u | u i ∈ chartBall r} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_failedRoots]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  change MeasurableSet {u | failedRoots I r u = S}
  rw [hEq]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet {u : I → SU2 | u i ∈ chartBall r} :=
    (measurable_pi_apply i : Measurable fun u : I → SU2 => u i) (measurableSet_chartBall hrπ)
  split_ifs
  · exact hm.compl
  · exact hm

def failedUnion (r : ℝ) (u : (I → SU2) × (I → SU2)) : Finset I :=
  failedRoots I r u.1 ∪ failedRoots I r u.2

theorem measurable_failedUnion {r : ℝ} (hrπ : r ≤ Real.pi) :
    Measurable (failedUnion I r) := by
  have h := measurable_failedRoots I hrπ
  unfold failedUnion
  fun_prop

/-- A connection between the two mark patches in the graph containing
all failed roots and the selected partition flags. -/
def connectionEvent {R : ℕ} (r : ℝ) (l k : Link 4 n) (t u : ℝ) :
    Set (((I → SU2) × (I → SU2)) × (Flag I R → Bool)) :=
  activeWalkConnection (incidenceGraph (shortGraph I) (flagSupport I))
    (combinedActivation (failedUnion I r))
    ((rootBall I l (t+4)).map Function.Embedding.inl)
    ((rootBall I k (u+4)).map Function.Embedding.inl)

/-- The geometric bound in the original, untruncated pair law extended
by bounded conditional flags. The radius cutoff of the finite flag index
is unrestricted. -/
theorem region_flag_connection_le {α β uV uP r η K : ℝ}
    (hα : 0 < α) (hβ : 1 ≤ β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (hη : 0 < η) (hK : 0 ≤ K) (V : Field n)
    (hV : ∀ f : Plaquette 4 n, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction f V ≤ uV)
    (ξ : NoiseConfig n j) (hξ : ∀ i ∈ collar n j I, i ∉ I → β*potential (ξ i) ≤ uP)
    (R : ℕ) (p : Flag I R → ((I → SU2) × (I → SU2)) → ℝ) (hp : ∀ a, Measurable (p a))
    (hp0 : ∀ a z, 0 ≤ p a z) (hp1 : ∀ a z, p a z ≤ 1)
    (hflag : ∀ a z, p a z ≤ flagBound η β K j a.2.val)
    (hbudget : (2*chartTail α β j uV uP r)*(β^2*stepBudget η K j) < 1)
    (l k : Link 4 n) (t u : ℝ) :
    let μ := regionLaw n j β α volume V I ξ
    let ρ := 2*chartTail α β j uV uP r
    (activationLaw (μ.prod μ) p).real (connectionEvent I r l k t u) ≤
      Real.exp (-(η/4)*(dist l k-(t+u+8))) *
        (volumeFactor (η/8) j * Real.exp ((η/8)*(t+4))*ρ/(1-ρ*(β^2*stepBudget η K j))) := by
  intro μ ρ
  let ν := μ.prod μ
  let b (a : Flag I R) := flagBound η β K j a.2.val
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  let _ : IsProbabilityMeasure μ := regionLaw_probability n j β α volume V I ξ
  let _ : IsProbabilityMeasure (activationLaw ν p) := activationLaw_probability ν p hp hp0 hp1
  have hq : 0 ≤ chartTail α β j uV uP r := Real.exp_nonneg _
  have hρ : 0 ≤ ρ := mul_nonneg (by norm_num) hq
  have hb (a : Flag I R) : 0 ≤ b a := flagBound_nonneg hη hK j a.2.val
  have hbad (T : Finset I) : ν.real {z | T ⊆ failedUnion I r z} ≤ ρ^T.card := by
    apply replica_union_tail_le μ (failedRoots I r) hq
    intro S
    simpa only [Finset.subset_iff, mem_failedRoots] using
      regionLaw_chart_failure_pattern n j hα hβ0 huV huP V hV I ξ hξ hr hrπ S
  have htail (T : Finset (I ⊕ Flag I R)) :
      (activationLaw ν p).real {z | ∀ a ∈ T, combinedActivation (failedUnion I r) z a} ≤
        ∏ a ∈ T, Sum.elim (fun _ => ρ) b a :=
    combinedActivation_tail_le ν (failedUnion I r) (measurable_failedUnion I hrπ) hρ hbad
      p hp hp0 hp1 b hb hflag T
  have hs (x : I) (hx : x ∈ rootBall I l (t+4)) (y : I) (hy : y ∈ rootBall I k (u+4)) :
      dist l k-(t+u+8) ≤ dist (position I R (.inl x)) (position I R (.inl y)) := by
    have h₁ := dist_triangle l (origin n j x.val) k
    have h₂ := dist_triangle (origin n j x.val) (origin n j y.val) k
    rw [dist_comm (origin n j y.val) k] at h₂
    dsimp only [position, Sum.elim_inl]
    linarith only [h₁,h₂,(mem_rootBall I _ _ _).mp hx,(mem_rootBall I _ _ _).mp hy]
  have h := incidence_connection_le (activationLaw ν p) (shortGraph I) (flagSupport I)
    (combinedActivation (failedUnion I r)) (position I R)
    (rootBall I l (t+4)) (rootBall I k (u+4)) b hρ (show 0 ≤ η/4 by positivity) hb hbudget
    (step_row_le I hη hβ hK R) hs htail
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hbudget).le
  exact mul_le_mul_of_nonneg_right (card_rootBall_le I (by positivity : 0 < η/8) l (t+4)) hρ

end ReplicaLaw

end Mettapedia.QuantumTheory.YangMills.WilsonReplicaPaths
