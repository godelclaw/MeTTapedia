import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse

/-!
# An isolated Wilson defect with no further classical cost

Flipping one link in the first connector direction produces a persistent
defect in the actual sixteen-path kernel. The incoming and outgoing axial
means have length one eighth. The six other incident link means vanish.
The same field on the next torus attains the pointwise maximum of every
single-link kernel. This obstructs charging a new deterministic cost per
bad scale. A neighborhood has a Haar cost even when the soft penalty is
zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Finset
open scoped Classical Quaternion Topology RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonPersistentDefect

open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedLaplace SU2WilsonAveragedCenter
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration

variable {n : ℕ}

def flip (n : ℕ) : Field n := fun l => if l.1 = 0 ∧ l.2 = 0 then minusOne else 1

private lemma unit_ne (n : ℕ) (μ : Fin 4) : (step (n := n) μ : Site 4 n) ≠ 0 := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  intro h
  have h' := congrFun h μ
  simp [step] at h'

private lemma double_zero (n : ℕ) : doubleSite (0 : Site 4 n) = 0 := by
  ext1 i
  exact map_zero _

private lemma point_zero (x : Site 4 n) (ε : Cell 4) :
    cellPoint x ε = 0 ↔ x = 0 ∧ ε = 0 := by
  have h : cellPoint (0 : Site 4 n) 0 = 0 := by
    ext1 i
    simp [cellPoint, cellOffset, double_zero]
  rw [← h, ← Prod.mk.injEq]
  exact (cellPoint_bijective 4 n).injective.eq_iff (a := (x, ε)) (b := (0, 0))

private def half : Cell 4 := Pi.single 0 1

private lemma point_before (x : Site 4 n) (ε : Cell 4) :
    cellPoint x ε + step 0 = 0 ↔ x + step 0 = 0 ∧ ε = half := by
  have h : cellPoint (0 : Site 4 n) half = step 0 := by
    ext1 i
    by_cases hi : i = 0 <;> simp [cellPoint, half, cellOffset, double_zero, step, hi]
  have he : cellPoint x ε + step 0 = 0 ↔
      cellPoint (x + step 0) ε = cellPoint (0 : Site 4 n) half := by
    rw [cellPoint_step, h]
    exact (add_eq_right (a := cellPoint x ε + step 0) (b := step 0)).symm
  rw [he, ← Prod.mk.injEq]
  exact (cellPoint_bijective 4 n).injective.eq_iff (a := (x + step 0, ε)) (b := (0, half))

private lemma walk_rest (x : Site 4 n) (ds : List (Fin 4)) (hd : 0 ∉ ds) :
    walk (flip n) x ds = 1 := by
  induction ds generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at hd
    rw [walk, ih _ hd.2]
    simp [flip, Ne.symm hd.1]

lemma connector_flip (x : Site 4 n) (ε : Cell 4) :
    connector (flip (doubleIndex n)) x ε = if x = 0 ∧ ε 0 = 1 then minusOne else 1 := by
  let l : List (Fin 4) := (if ε 1 = 1 then [1] else []) ++
    (if ε 2 = 1 then [2] else []) ++ (if ε 3 = 1 then [3] else [])
  have h : 0 ∉ l := by unfold l; split_ifs <;> decide
  have hd : doubleSite x = 0 ↔ x = 0 := by
    rw [← double_zero n, doubleSite_injective.eq_iff]
  have hdir : directions ε = if ε 0 = 1 then 0 :: l else l := by
    unfold directions l
    split_ifs <;> simp
  rw [connector, hdir]
  split_ifs with he
  all_goals first | rw [walk, walk_rest _ _ h] | rw [walk_rest _ _ h]
  all_goals simp_all [flip]

private lemma self_inv : minusOne⁻¹ = minusOne :=
  inv_eq_of_mul_eq_one_left minusOne_mul_self

def sign (ε : Cell 4) : ℍ := if ε 0 = 1 then -(1 : ℍ) else 1

lemma sum_sign : ∑ ε : Cell 4, sign ε = 0 := by
  have h (ε : Cell 4) : sign (ε + half) = -sign ε := by
    simp only [sign, Pi.add_apply, half, Pi.single_eq_same]
    generalize ε 0 = i
    fin_cases i <;> norm_num
  have hh := Equiv.sum_comp (Equiv.addRight half) sign
  simp only [Equiv.coe_addRight, h, sum_neg_distrib] at hh
  have h2 : (2 : ℝ) • ∑ ε : Cell 4, sign ε = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hh
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma outgoing (μ : Fin 4) (ε : Cell 4) :
    quaternion (path (flip (doubleIndex n)) (0, μ) ε) =
      sign ε - (if μ = 0 ∧ ε = 0 then (1:ℍ)+1 else 0) := by
  have hn := unit_ne n μ
  rw [path, connector_flip, connector_flip]
  by_cases hm : μ = 0
  · subst μ
    by_cases h : ε = 0
    · subst ε
      simp [sign, flip, point_zero, point_before, hn, quaternion_minusOne]
    · simp [sign, flip, point_zero, point_before, hn, h]
      split <;> simp [quaternion_minusOne]
  · simp [sign, flip, hm, hn]
    split <;> simp [quaternion_minusOne]

lemma incoming {x : Site 4 n} {μ : Fin 4} (hx : x + step μ = 0) (ε : Cell 4) :
    quaternion (path (flip (doubleIndex n)) (x, μ) ε) =
      sign ε + (if μ = 0 ∧ ε = half then (1:ℍ)+1 else 0) := by
  have hn : x ≠ 0 := by rintro rfl; exact unit_ne n μ (by simpa using hx)
  rw [path, connector_flip, connector_flip]
  by_cases hm : μ = 0
  · subst μ
    by_cases h : ε = half
    · subst ε
      have hh : half 0 = 1 := by simp [half]
      simp [sign, flip, point_zero, point_before, hx, hn, hh]
    · simp [sign, flip, point_zero, point_before, hx, hn, h]
      split <;> simp [quaternion_minusOne]
  · simp [sign, flip, hm, hx, hn]
    split <;> simp [quaternion_minusOne]

lemma ordinary {x : Site 4 n} {μ : Fin 4} (hx : x ≠ 0)
    (hy : x + step μ ≠ 0) (ε : Cell 4) :
    path (flip (doubleIndex n)) (x, μ) ε = 1 := by
  rw [path, connector_flip, connector_flip]
  by_cases hm : μ = 0
  · subst μ
    simp [flip, point_zero, point_before, hx, hy]
  · simp [flip, hx, hy, hm]

def lengthAt (x : Site 4 n) (μ : Fin 4) : ℝ :=
  if x = 0 ∨ x + step μ = 0 then (if μ = 0 then 1/8 else 0) else 1

theorem center (x : Site 4 n) (μ : Fin 4) :
    mean (flip (doubleIndex n)) (x, μ) =
      lengthAt x μ • quaternion (flip n (x, μ)) := by
  by_cases hx : x = 0
  · subst x
    by_cases h : μ = 0
    · simp only [mean, outgoing, h, true_and, sum_sub_distrib, sum_sign, sum_ite_eq',
        mem_univ, ite_true, zero_sub, lengthAt, true_or, flip, and_self, quaternion_minusOne]
      module
    · simp [mean, outgoing, h, sum_sign, lengthAt]
  by_cases hy : x + step μ = 0
  · by_cases h : μ = 0
    · subst μ
      simp only [mean, incoming hy, true_and, sum_add_distrib, sum_sign, sum_ite_eq',
        mem_univ, ite_true, zero_add, lengthAt, or_true, flip, hx, hy, false_and,
        ite_false, quaternion_one]
      module
    · simp [mean, incoming hy, h, sum_sign, lengthAt, hy]
  · rw [show mean (flip (doubleIndex n)) (x, μ) = mean (1 : Field (doubleIndex n)) (x, μ) by
      simp only [mean, ordinary hx hy]
      simp [path, connector, SU2WilsonAveragedLinearization.walk_one]]
    simp [SU2WilsonAveragedLimit.mean_one, lengthAt, hx, hy, flip]

theorem aligned (l : Link 4 n) :
    pairing (flip n l) (mean (flip (doubleIndex n)) l) =
      ‖mean (flip (doubleIndex n)) l‖ := by
  obtain ⟨x, μ⟩ := l
  have hn : 0 ≤ lengthAt x μ := by unfold lengthAt; split_ifs <;> norm_num
  rw [center, pairing, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, norm_quaternion, Real.norm_eq_abs, abs_of_nonneg hn]
  simp

theorem maximal {s : ℝ} (hs : 0 ≤ s) (l : Link 4 n) (v : SU2) :
    rho s (mean (flip (doubleIndex n)) l) v ≤
      rho s (mean (flip (doubleIndex n)) l) (flip n l) := by
  apply div_le_div_of_nonneg_right _ (Z_pos _ _).le
  simp only [weight, ContinuousMap.coe_mk, Real.exp_le_exp, aligned]
  exact mul_le_mul_of_nonneg_left (abs_le.mp (abs_pairing_le _ _)).2 hs

lemma cost_zero (n : ℕ) : softPenalty (flip n) (flip (doubleIndex n)) = 0 := by
  simp [softPenalty, aligned]

theorem transverse (s : ℝ) (x : Site 4 n) (μ : Fin 4) (hμ : μ ≠ 0)
    (hx : x = 0 ∨ x + step μ = 0) (v : SU2) :
    rho s (mean (flip (doubleIndex n)) (x, μ)) v = 1 := by
  simp [center, lengthAt, hx, hμ]

lemma face (x : Site 4 n) (π : Plane 4) :
    SU2WilsonBlockIntegration.potential (holonomy (fun i => flip n (linkAt (x,π) i))) =
      if π.val.1 = 0 then
        (if x = 0 then 2 else 0) + (if x + step π.val.2 = 0 then 2 else 0)
      else 0 := by
  have hν : π.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) π.property)
  have he : SU2WilsonBlockIntegration.potential minusOne = 2 := by
    rw [Thermal.potential_eq, scalar_eq_quaternion_re, quaternion_minusOne]
    norm_num
  by_cases hm : π.val.1 = 0
  · by_cases hx : x = 0
    · subst x
      simp [holonomy, linkAt, flip, hm, hν, unit_ne, he]
    · by_cases hy : x + step π.val.2 = 0
      · simp [holonomy, linkAt, flip, hm, hν, hx, hy, self_inv, he]
      · simp [holonomy, linkAt, flip, hm, hν, hx, hy, SU2WilsonAssembly.Periodic.potential_one]
  · simp [holonomy, linkAt, flip, hm, hν, SU2WilsonAssembly.Periodic.potential_one]

theorem action (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n (flip n) = 12 := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply, Fintype.sum_prod_type, sum_comm]
  have h (π : Plane 4) :
      ∑ x : Site 4 n, SU2WilsonBlockIntegration.potential
        (holonomy (fun i => flip n (linkAt (x,π) i))) = if π.val.1 = 0 then 4 else 0 := by
    by_cases hm : π.val.1 = 0
    · simp only [face, hm, ite_true, sum_add_distrib, add_eq_zero_iff_eq_neg]
      norm_num
    · simp [face, hm]
  simp_rw [h]
  rw [← sum_filter]
  have hc : #{π : Plane 4 | π.val.1 = 0} = 3 := by decide
  norm_num [hc]

def repeated (n : ℕ) : (j : ℕ) → History n j
  | 0 => flip (doubleIndex n)
  | j+1 => (flip (scaleIndex n (j+2)), repeated n j)

lemma finest (n : ℕ) : ∀ j, finestField n j (repeated n j) = flip (scaleIndex n (j+1)) := by
  intro j
  cases j <;> rfl

theorem penalty (n : ℕ) : ∀ j, historyPenalty n j (flip n, repeated n j) = 0 := by
  intro j
  induction j with
  | zero => exact cost_zero n
  | succ j ih =>
    change softPenalty (finestField n j (repeated n j)) (flip (scaleIndex n (j+2))) +
      historyPenalty n j (flip n, repeated n j) = 0
    rw [finest, ih, add_zero]
    exact cost_zero (scaleIndex n (j+1))

theorem classical (n j : ℕ) (α : ℝ) :
    historyAction n j α (flip n, repeated n j) = 12 := by
  simp only [historyAction, ContinuousMap.coe_mk, finest, action, penalty, mul_zero, add_zero]

open SU2WilsonAveragedLimit

theorem no_depth_charge {c : ℝ} (hc : 0 < c) (n : ℕ) (α : ℝ) :
    ∃ j : ℕ, minimumAction n j α (flip n) < c * (j+1) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (12 / c)
  rw [div_lt_iff₀ hc] at hj
  refine ⟨j, (minimumAction_le n j α (flip n) (repeated n j)).trans_lt ?_⟩
  rw [classical]
  linarith

theorem free_energy {α : ℝ} (hα : 0 ≤ α) (n j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, generatedFreeEnergy n j β α (flip n) / β < 12 + ε := by
  apply (tendsto_generatedFreeEnergy_div n j hα (flip n)).eventually (p := fun v => v < 12 + ε)
  apply gt_mem_nhds
  refine (minimumAction_le n j α (flip n) (repeated n j)).trans_lt ?_
  rw [classical]
  exact lt_add_of_pos_right _ hε

open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian

/-- The extra cost per step comes solely from the radial normalizers. -/
def entropy (s : ℝ) := 8 * kernelCorrection s - 2 * kernelCorrection (s/8)

lemma radial (s r : ℝ) : radialRemainder s r =
    kernelCorrection s - kernelCorrection (s*r) := by
  rw [radialRemainder, radialZ_scale s r]
  simp only [kernelCorrection, radialZ, one_smul]
  ring

lemma one_link (x : Site 4 n) (μ : Fin 4) (s : ℝ) :
    relativeKernelCost s (mean (flip (doubleIndex n)) (x, μ)) (flip n (x,μ)) =
      (if x = 0 then kernelCorrection s -
        (if μ = 0 then kernelCorrection (s/8) else 0) else 0) +
      (if x = -step μ then kernelCorrection s -
        (if μ = 0 then kernelCorrection (s/8) else 0) else 0) := by
  have hn : 0 ≤ lengthAt x μ := by unfold lengthAt; split_ifs <;> norm_num
  have hz : kernelCorrection 0 = 0 := by
    simp [kernelCorrection, Z, weight]
  rw [relativeKernelCost_eq, aligned, sub_self, mul_zero, zero_add, radial,
    center, norm_smul, norm_quaternion, Real.norm_eq_abs, abs_of_nonneg hn, mul_one]
  simp only [lengthAt, add_eq_zero_iff_eq_neg]
  by_cases hx : x = 0
  · have hy : x ≠ -step μ := by rw [hx]; simpa using unit_ne n μ
    rw [ite_eq_left hx, ite_eq_right hy, ite_eq_left (Or.inl hx), add_zero]
    split <;> simp [hz, div_eq_mul_inv]
  · rw [ite_eq_right hx, zero_add]
    by_cases hy : x = -step μ
    · rw [ite_eq_left hy, ite_eq_left (Or.inr hy)]
      split <;> simp [hz, div_eq_mul_inv]
    · rw [ite_eq_right hy, ite_eq_right (not_or.mpr ⟨hx,hy⟩), mul_one, sub_self]

theorem joint (n : ℕ) (β α : ℝ) :
    jointCost β α (flip n) (flip (doubleIndex n)) = 12*β + entropy (α*β) := by
  rw [jointCost, action, Fintype.sum_prod_type, sum_comm]
  simp_rw [one_link]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  norm_num [Fin.sum_univ_four, entropy]
  ring

/-- Pointwise cost of the full history, relative to aligned unit kernels. -/
theorem normalized (n j : ℕ) (β α : ℝ) :
    historyCost n j β α (flip n, repeated n j) = 12*β + (j+1)*entropy (α*β) := by
  induction j with
  | zero => rw [historyCost_zero, repeated, joint]; norm_num
  | succ j ih =>
    rw [historyCost_succ, repeated, finest]
    change jointCost β α (flip (scaleIndex n (j+1)))
      (flip (doubleIndex (scaleIndex n (j+1)))) + historyCost n j β α (flip n, repeated n j) -
        β * SU2WilsonAssembly.ScaleTwo.totalAction _ _ = _
    rw [joint, ih, action]
    push_cast
    ring

lemma correction_deriv (s : ℝ) :
    HasDerivAt kernelCorrection (1 - radialMean s 1) s := by
  have he : kernelCorrection = (fun t => t - Real.log (radialZ 1 t)) := by
    funext t
    rw [kernelCorrection, radialZ_scale 1 t, one_mul, radialZ, one_smul]
  rw [he]
  simpa only [one_mul, radialMean_scale 1 s, Pi.sub_def] using
    (hasDerivAt_id' s).sub (hasDerivAt_log_radialZ 1 s)

/-- Integration of the radial Ward estimate at inverse temperature. -/
theorem correction_log {s : ℝ} (hs : 1 ≤ s) :
    |kernelCorrection s - 3/2 * Real.log s| ≤ 66 := by
  have hp : 0 < s := by linarith
  let f (x : ℝ) := kernelCorrection x⁻¹ - 3/2 * Real.log x⁻¹
  let d (x : ℝ) := (x⁻¹)^2*(radialMean x⁻¹ 1-1) + 3*x⁻¹/2
  have h (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) : HasDerivAt f (d x) x := by
    have hh : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have h₁ := (hasDerivAt_id' x).inv hh
    convert! (((correction_deriv x⁻¹).sub
      ((Real.hasDerivAt_log (inv_ne_zero hh)).const_mul (3/2))).comp x h₁) using 1
    dsimp [d]
    field_simp
    ring
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Ioi (0 : ℝ)) (f' := d) (C := 64)
    (fun x hx => (h x hx).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact SU2WilsonAveragedThermalResponse.radialMean_leading_error
        (inv_pos.mpr (Set.mem_Ioi.mp hx))) (convex_Ioi _)
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (inv_pos.mpr hp))
  have hz : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  simp only [f, inv_inv, inv_one, Real.log_one, mul_zero, sub_zero, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hz)] at he
  have hu := kernelCorrection_le_log (s := 1) le_rfl
  rw [Real.log_one] at hu
  have hl := kernelCorrection_nonneg (s := 1) zero_le_one
  rw [abs_le] at he ⊢
  constructor <;> linarith [inv_pos.mpr hp]

theorem entropy_log {s : ℝ} (hs : 8 ≤ s) : |entropy s - 9 * Real.log s| ≤ 681 := by
  have ha := abs_le.mp (correction_log (s := s) (by linarith))
  have hb := abs_le.mp (correction_log (s := s/8) (by linarith))
  rw [Real.log_div (by linarith) (by norm_num)] at hb
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  unfold entropy
  rw [abs_le]
  constructor <;> linarith

open MeasureTheory SU2WilsonAssembly.ScaleTwo

private lemma reflected (p : Plaquette 4 n) (i : Fin 4) (V : Field n) :
    plaquetteAction p (V * fun l => if l = linkAt p i then minusOne else 1) =
      2 - plaquetteAction p V := by
  let W : Field n := fun l => if l = linkAt p i then minusOne else 1
  have hw (j : Fin 4) : W (linkAt p j) = if j = i then minusOne else 1 := by
    simp [W, (linkAt_injective p).eq_iff]
  have he : quaternion (holonomy (fun j => (V*W) (linkAt p j))) =
      -quaternion (holonomy (fun j => V (linkAt p j))) := by
    fin_cases i <;> simp [holonomy, hw, mul_inv_rev, self_inv, quaternion_minusOne]
  change plaquetteAction p (V * W) = _
  rw [plaquetteAction_apply, plaquetteAction_apply, Thermal.potential_eq, Thermal.potential_eq,
    scalar_eq_quaternion_re, scalar_eq_quaternion_re, he, Quaternion.re_neg]
  ring

/-- A zero mean on any one of the four links enforces an exact unit
expected action. The statement integrates against the full block kernel. -/
theorem thermal (s : ℝ) (U : Field (doubleIndex n)) (p : Plaquette 4 n)
    (i : Fin 4) (hz : mean U (linkAt p i) = 0) :
    (∫ V : Field n, density n s (V,U) * plaquetteAction p V) = 1 := by
  let W : Field n := fun l => if l = linkAt p i then minusOne else 1
  let P (V : Field n) := density n s (V,U)
  let F (V : Field n) := P V * plaquetteAction p V
  have hP : Continuous P := by unfold P; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hm := field_mul_preserving W
  have hi := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable hF.stronglyMeasurable
  rw [hm.map_eq] at hi
  have hp (V : Field n) : P (V*W) = P V := by
    refine prod_congr rfl fun l _ => ?_
    by_cases h : l = linkAt p i
    · subst l; simp [hz]
    · simp [W, h]
  have he (V : Field n) : F (V*W) = 2*P V - F V := by
    have hh : plaquetteAction p (V*W) = 2 - plaquetteAction p V := reflected _ _ _
    unfold F
    rw [hp, hh]
    ring
  simp_rw [he] at hi
  have ci {g : Field n → ℝ} (h : Continuous g) : Integrable g :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume h
  have hu : ∫ V, P V = 1 := integral_density _ _ _
  rw [integral_sub ((ci hP).const_mul _) (ci hF), integral_const_mul, hu] at hi
  change ∫ V, F V = 1
  linarith

theorem transverse_face (s : ℝ) (p : Plaquette 4 n) (i : Fin 4)
    (hi : (linkAt p i).2 ≠ 0)
    (hx : (linkAt p i).1 = 0 ∨ (linkAt p i).1 + step (linkAt p i).2 = 0) :
    (∫ V : Field n, density n s (V, flip (doubleIndex n)) * plaquetteAction p V) = 1 := by
  apply thermal _ _ _ i
  change mean (flip (doubleIndex n)) ((linkAt p i).1, (linkAt p i).2) = 0
  rw [center]
  simp [lengthAt, hx, hi]

/-- The four plaquettes of one orientation meeting the origin. -/
def corners (n : ℕ) (π : Plane 4) : Fin 4 → Site 4 n :=
  ![0, -step π.val.1, -step π.val.2, -step π.val.1 - step π.val.2]

lemma distinct (n : ℕ) (π : Plane 4) : Function.Injective (corners n π) := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  have he := ne_of_lt π.property
  intro i j hij
  have h := congrFun hij π.val.1
  have h' := congrFun hij π.val.2
  fin_cases i <;> fin_cases j <;> first | rfl | simp [corners, step, he, he.symm] at h h'

lemma around (n : ℕ) (s : ℝ) (π : Plane 4) (k : Fin 4) :
    (∫ V : Field n, density n s (V, flip (doubleIndex n)) *
      plaquetteAction (corners n π k, π) V) = 1 := by
  have hν : π.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) π.property)
  fin_cases k
  · exact transverse_face s _ 3 hν (.inl rfl)
  · refine transverse_face s _ 1 ?_ ?_
    · exact hν
    left
    simp [linkAt, corners]
  · refine transverse_face s _ 3 ?_ ?_
    · exact hν
    right
    simp [linkAt, corners]
  · refine transverse_face s _ 1 ?_ ?_
    · exact hν
    right
    simp [linkAt, corners]
    abel

/-- All 24 faces at the origin have unit expected Wilson potential. The full
output therefore has expected action at least twice the input action, for
every kernel parameter, however large. -/
theorem forward_action (n : ℕ) (s : ℝ) :
    2 * totalAction (doubleIndex n) (flip (doubleIndex n)) ≤
      ∫ V : Field n, density n s (V, flip (doubleIndex n)) * totalAction n V := by
  let F (p : Plaquette 4 n) (V : Field n) :=
    density n s (V, flip (doubleIndex n)) * plaquetteAction p V
  have val (V : Field n) : density n s (V, flip (doubleIndex n)) * totalAction n V =
      ∑ p, F p V := by simp only [F, totalAction_apply, plaquetteAction_apply, mul_sum]
  have ci (p : Plaquette 4 n) : Integrable (F p) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by unfold F; fun_prop)
  have nn (p : Plaquette 4 n) : 0 ≤ ∫ V, F p V :=
    integral_nonneg fun V => mul_nonneg (density_pos _ _ _).le
      (by rw [plaquetteAction_apply]; exact (potential_bounds _).1)
  simp_rw [val]
  rw [integral_finsetSum _ (fun p _ => ci p), Fintype.sum_prod_type, sum_comm, action]
  have hcard : Fintype.card (Plane 4) = 6 := by decide
  calc
    _ = ∑ _π : Plane 4, ∑ _i : Fin 4, (1 : ℝ) := by norm_num [hcard]
    _ ≤ _ := by
      apply sum_le_sum
      intro π _
      rw [show (∑ _i : Fin 4, (1 : ℝ)) = ∑ i, ∫ V, F (corners n π i,π) V from
        sum_congr rfl fun i _ => (around n s π i).symm]
      exact sum_le_sum_of_injOn (corners n π) (distinct n π).injOn (subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => nn _)

end Mettapedia.QuantumTheory.YangMills.WilsonPersistentDefect
