import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
import Mettapedia.ProbabilityTheory.QuadraticChartSchur

/-!
# Axial conditional chains of the averaged Wilson kernel

With the older and retained fields fixed, each current incoming factor is
a single-link factor. Each rooted outgoing row has two adjacent cells of
links in one direction and one transverse line. The corresponding Gaussian
crossing elimination keeps the exact rank-one outgoing stiffness.

A low incoming radius is witnessed by the potential on the ordered legs
of that row. Selected low radii in the older field can therefore be
charged to a local source under the actual normalized pinned history.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge MaxwellAveragedBlock
open WilsonMaxwellBlock (parity)
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedOddRows SU2WilsonAveragedKernel

abbrev Line (n : ℕ) := Fin 4 × Site 4 n

/-- The axial coordinate is suppressed and all transverse coordinates remain. -/
def line {n : ℕ} (l : Link 4 n) : Line n :=
  (l.2, Function.update l.1 l.2 0)

def next {n : ℕ} (l : Link 4 n) : Link 4 n := (l.1 + step l.2, l.2)

@[simp] theorem line_next {n : ℕ} (l : Link 4 n) : line (next l) = line l := by
  unfold line next
  refine Prod.ext rfl ?_
  funext i
  by_cases hi : i = l.2
  · subst i
    simp
  · simp [step, hi]

@[simp] theorem half_crossing {n : ℕ} (l : Link 4 n) (ε : CrossingOffset l.2) :
    halfLink (crossingLink l ε) = l :=
  halfLink_cellPoint l.1 ε.val l.2

@[simp] theorem half_within {n : ℕ} (l : Link 4 n) (ε : CrossingOffset l.2) :
    halfLink (withinLink l ε) = l :=
  halfLink_cellPoint l.1 (withinOffset l.2 ε) l.2

/-- The actual coarse kernel row uses only its two axial neighboring
cells. Both fields are in the same rooted gauge coordinates. -/
theorem mean_eq_of_two_cells {n : ℕ} (U W : Link 4 (doubleIndex n) → SU2)
    (hU : gaugeFix U = U) (hW : gaugeFix W = W) (l : Link 4 n)
    (h : ∀ e, halfLink e = l ∨ halfLink e = next l → U e = W e) :
    mean U l = mean W l := by
  rw [rooted_mean_eq_crossing_sum U hU, rooted_mean_eq_crossing_sum W hW]
  congr 1
  apply sum_congr rfl
  intro ε _
  have hnext := h (withinLink (next l) ε) (Or.inr (half_within (next l) ε))
  simp only [next] at hnext
  rw [h _ (Or.inl (half_within l ε)), h _ (Or.inl (half_crossing l ε)), hnext]

/-- All factors of the fixed older and retained conditional weight can
be grouped by axial line. The incoming and outgoing factors retain the
actual Haar normalizations. -/
theorem conditional_weight_lines {n : ℕ} (s : ℝ)
    (T : Link 4 (doubleIndex n) → ℍ) (U : Link 4 (doubleIndex n) → SU2)
    (V : Link 4 n → SU2) :
    (∏ e, rho s (T e) (U e)) * (∏ l, rho s (mean U l) (V l)) =
      ∏ k : Line n,
        (∏ e : {e : Link 4 (doubleIndex n) // line (halfLink e) = k},
          rho s (T e.val) (U e.val)) *
        ∏ l : {l : Link 4 n // line l = k}, rho s (mean U l.val) (V l.val) := by
  rw [prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (Fintype.prod_fiberwise (fun e : Link 4 (doubleIndex n) => line (halfLink (n:=n) e))
      (fun e => rho s (T e) (U e))).symm
    (Fintype.prod_fiberwise (line (n:=n)) (fun l => rho s (mean U l) (V l))).symm

theorem mean_eq_of_line {n : ℕ} (U W : Link 4 (doubleIndex n) → SU2)
    (hU : gaugeFix U = U) (hW : gaugeFix W = W) (l : Link 4 n)
    (h : ∀ e, line (halfLink e) = line l → U e = W e) :
    mean U l = mean W l := by
  apply mean_eq_of_two_cells U W hU hW l
  intro e he
  apply h
  rcases he with he | he
  · rw [he]
  · rw [he, line_next]

private lemma parity_cellPoint_eq {n : ℕ} (x : Site 4 n) (ε : Cell 4) (i : Fin 4) :
    parity (cellPoint x ε) i = ε i := by
  apply Fin.ext
  change (cellPoint x ε i).val % 2 = (ε i).val
  rw [val_cellPoint]
  have h := (ε i).isLt
  omega

/-- Lift a coarse array to all its crossing links and set the within-cell
links to zero. In particular this lift vanishes on the rooted tree. -/
def crossingLift {n : ℕ} (c : Link 4 n → ℝ) (e : Link 4 (doubleIndex n)) : ℝ :=
  if parity e.1 e.2 = 1 then c (halfLink e) else 0

theorem crossingLift_tree {n : ℕ} (c : Link 4 n → ℝ) (e : Link 4 (doubleIndex n))
    (he : IsTree e) : crossingLift c e = 0 := by
  simp [crossingLift, he.1]

/-- The physical scalar linear block is a right inverse on this lift. -/
theorem block_crossingLift {n : ℕ} (c : Link 4 n → ℝ) :
    MaxwellAveragedBlock.block (crossingLift c) = c := by
  funext l
  unfold MaxwellAveragedBlock.block
  rw [← (offsetEquiv l.2).symm.sum_comp
    (fun ε : Cell 4 => crossingLift c (cellPoint l.1 ε,l.2) +
      crossingLift c (cellPoint l.1 ε+step l.2,l.2))]
  rw [Fintype.sum_prod_type, sum_comm]
  have hrow (ε : CrossingOffset l.2) :
      (∑ k : Fin 2,
        (crossingLift c (cellPoint l.1 ((offsetEquiv l.2).symm (k,ε)),l.2) +
         crossingLift c (cellPoint l.1 ((offsetEquiv l.2).symm (k,ε))+step l.2,l.2))) =
        2*c l := by
    have h0 : (offsetEquiv l.2).symm (0,ε) = withinOffset l.2 ε := rfl
    have h1 : (offsetEquiv l.2).symm (1,ε) = ε.val := by
      change Function.update ε.val l.2 1 = ε.val
      simpa only [ε.property] using Function.update_eq_self l.2 ε.val
    have hnext : cellPoint l.1 ε.val + step l.2 =
        cellPoint (l.1+step l.2) (withinOffset l.2 ε) := by
      rw [cellPoint_step, cellPoint_within_add]
    rw [Fin.sum_univ_two, h0, h1, cellPoint_within_add, hnext]
    simp only [crossingLift, parity_cellPoint_eq, ε.property, withinOffset,
      Function.update_self, zero_ne_one, ite_false, ite_true, halfLink_cellPoint,
      Prod.eta, zero_add, add_zero]
    ring
  simp_rw [hrow]
  rw [sum_const, card_univ, card_crossingOffset, nsmul_eq_mul]
  push_cast
  ring

/-- Exactly eight old free links realize one link of the coarse array. -/
theorem crossingLift_mass {n : ℕ} (c : Link 4 n → ℝ) :
    (∑ e, crossingLift c e ^ 2) = 8 * ∑ l, c l ^ 2 := by
  classical
  have hcell (x : Site 4 n) (μ : Fin 4) :
      (∑ ε : Cell 4, crossingLift c (cellPoint x ε, μ)^2) = 8*c (x, μ)^2 := by
    rw [← (offsetEquiv μ).symm.sum_comp
      (fun ε : Cell 4 => crossingLift c (cellPoint x ε, μ)^2)]
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [crossingLift, parity_cellPoint_eq, offsetEquiv, Equiv.coe_fn_symm_mk,
      Function.update_self, halfLink_cellPoint]
    simp_rw [Fin.sum_univ_two]
    simp only [zero_ne_one, ite_false, ite_true, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add]
    rw [sum_const, card_univ, card_crossingOffset, nsmul_eq_mul]
    norm_num
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [← sum_cells (fun x => crossingLift c (x, _) ^ 2), hcell, ← mul_sum]
  rw [sum_comm]

/-- A stationary older Gaussian response spends a leading-order amount
of the score variance. Only the upper precision on rooted coordinates is
needed for this lower bound. The test field uses actual crossing links. -/
theorem older_score_energy_lower {n : ℕ} (c : Link 4 n → ℝ)
    (P : (Link 4 (doubleIndex n) → ℝ) →ₗ[ℝ] (Link 4 (doubleIndex n) → ℝ) →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, P x y = P y x)
    (hpos : ∀ x, (∀ e, IsTree e → x e = 0) → 0 ≤ P x x)
    (hupper : ∀ x, (∀ e, IsTree e → x e = 0) → P x x ≤ 17 * ∑ e, (x e)^2)
    (y : Link 4 (doubleIndex n) → ℝ) (hy : ∀ e, IsTree e → y e = 0)
    (hstationary : ∀ x, (∀ e, IsTree e → x e = 0) →
      P y x = 4 * ∑ l, c l * MaxwellAveragedBlock.block x l) :
    (2/17 : ℝ) * (∑ l, (c l)^2) ≤ P y y := by
  let x := crossingLift c
  have hx : ∀ e, IsTree e → x e = 0 := crossingLift_tree c
  have hu := hupper x hx
  change _ ≤ 17 * ∑ e, (crossingLift c e)^2 at hu
  rw [crossingLift_mass] at hu
  have hm := hstationary x hx
  change P y x = 4 * ∑ l, c l * MaxwellAveragedBlock.block (crossingLift c) l at hm
  rw [block_crossingLift] at hm
  simp only [← pow_two] at hm
  have hn := hpos (y - (1/34 : ℝ) • x) (fun e he => by
    simp [Pi.sub_apply, Pi.smul_apply, hy e he, hx e he])
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hsym x y] at hn
  linarith only [hn, hm, hu]

section Gaussian
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian translation left after integrating the independent
incoming linear coordinates of the free crossing links of a row. -/
def crossingMeanShift (r : E) : E :=
  (-(8 : ℝ) / (64 + Fintype.card I)) • r

/-- Complete the actual rank-one crossing quadratic. The outer mismatch
`r` is evaluated with the free crossing values at their incoming means.
The vector dimension is arbitrary, in particular all three colours. -/
theorem crossing_quadratic_split (r : E) (z : I → E) :
    (∑ i, ‖z i‖^2) + ‖r + (1/8 : ℝ) • ∑ i, z i‖^2 =
      (64 / (64 + (Fintype.card I : ℝ))) * ‖r‖^2 +
        (∑ i, ‖z i - crossingMeanShift (I := I) r‖^2) +
        ‖(1/8 : ℝ) • ∑ i, (z i - crossingMeanShift (I := I) r)‖^2 := by
  classical
  let c : ℝ := Fintype.card I
  let q := ∑ i, z i
  let k : ℝ := -(8 : ℝ) / (64+c)
  have hp : 0 < 64+c := by dsimp [c]; positivity
  have hz : (∑ i, (z i - crossingMeanShift (I := I) r)) = q - (c*k) • r := by
    simp only [sum_sub_distrib, sum_const, card_univ]
    change q - Fintype.card I • (k • r) = _
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hd : (∑ i, ‖z i - crossingMeanShift (I := I) r‖^2) =
      (∑ i, ‖z i‖^2) - 2*k*⟪q,r⟫_ℝ + c*k^2*‖r‖^2 := by
    simp_rw [crossingMeanShift, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, ← mul_sum, ← sum_inner]
    ring
  have h₁ : ‖r + (1/8 : ℝ) • q‖^2 =
      ‖r‖^2 + (1/8 : ℝ)^2*‖q‖^2 + 2*(1/8)*⟪q,r⟫_ℝ := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm r q]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h₂ : ‖(1/8 : ℝ) • (q - (c*k) • r)‖^2 =
      (1/8 : ℝ)^2*(‖q‖^2 - 2*(c*k)*⟪q,r⟫_ℝ + (c*k)^2*‖r‖^2) := by
    rw [norm_smul, mul_pow, norm_sub_sq_real, norm_smul, real_inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  change _ + ‖r + (1/8 : ℝ) • q‖^2 = (64/(64+c))*‖r‖^2 + _ + _
  rw [hz, hd, h₁, h₂]
  dsimp only [k]
  field_simp [hp.ne']
  ring

/-- At most eight free crossing links in a single four-dimensional row. -/
theorem crossing_stiffness_ge {m : ℕ} (hm : m ≤ 8) :
    (8/9 : ℝ) ≤ 64 / (64+(m:ℝ)) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<64+m)).mpr
  have hm' : (m:ℝ) ≤ 8 := by exact_mod_cast hm
  linarith only [hm']

end Gaussian

section CurrentSchur

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Solve the stationary current extension with fixed pins. The incoming
linearized field is `m` and `Q` is the outgoing block derivative. -/
theorem exists_current_stationary [FiniteDimensional ℝ E] [CompleteSpace F]
    (N : Submodule ℝ E) (Q : E →L[ℝ] F) (m h : E) :
    ∃ y : E, y - h ∈ N ∧ ∀ v ∈ N, ⟪y - m, v⟫_ℝ + ⟪Q y, Q v⟫_ℝ = 0 := by
  let : CompleteSpace N := FiniteDimensional.complete ℝ N
  let q := Q.comp N.subtypeL
  let H : N →L[ℝ] N →L[ℝ] ℝ := innerSL ℝ + (innerSL ℝ).comp (q.adjoint.comp q)
  let L : N →L[ℝ] ℝ := (innerSL ℝ (m - h)).comp N.subtypeL -
    (innerSL ℝ (Q h)).comp q
  have hH (x v : N) : H x v = ⟪x, v⟫_ℝ + ⟪q x, q v⟫_ℝ := by
    simp only [H, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hpos (x : N) (hx : x ≠ 0) : 0 < H x x := by
    rw [hH, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨d, hd, _⟩ := Mettapedia.ProbabilityTheory.QuadraticChartSchur.exists_unique_stationary
    H hpos L
  refine ⟨h + d, by simpa only [add_sub_cancel_left] using d.property, ?_⟩
  intro v hv
  have hstat := congrArg (fun B : N →L[ℝ] ℝ => B ⟨v, hv⟩) hd
  change H d ⟨v, hv⟩ = L ⟨v, hv⟩ at hstat
  rw [hH] at hstat
  change ⟪(d : E), v⟫_ℝ + ⟪Q d, Q v⟫_ℝ =
    ⟪m - h, v⟫_ℝ - ⟪Q h, Q v⟫_ℝ at hstat
  simp only [map_add, inner_sub_left, inner_add_left] at hstat ⊢
  linarith only [hstat]

/-- The quadratic current integral has its exact stationary value plus
the positive fluctuation energy on free directions. -/
theorem current_stationary_square (Q : E →L[ℝ] F) (m y v : E)
    (hstat : ⟪y - m, v⟫_ℝ + ⟪Q y, Q v⟫_ℝ = 0) :
    ‖y + v - m‖^2 + ‖Q (y + v)‖^2 =
      ‖y - m‖^2 + ‖Q y‖^2 + ‖v‖^2 + ‖Q v‖^2 := by
  rw [show y + v - m = (y - m) + v by abel, map_add, norm_add_sq_real, norm_add_sq_real]
  linarith only [hstat]

/-- The reference score loses its entire free-current linear term
under the same stationary extension. -/
theorem current_stationary_score (Q : E →L[ℝ] F) (m y a z v : E)
    (hstat : ⟪y - m, v⟫_ℝ + ⟪Q y, Q v⟫_ℝ = 0) :
    ⟪y - m, a + v - z⟫_ℝ + ⟪Q y, Q (a + v)⟫_ℝ =
      ⟪y - m, a - z⟫_ℝ + ⟪Q y, Q a⟫_ℝ := by
  simp only [map_add, inner_sub_right, inner_add_right]
  linarith only [hstat]

/-- The shift costs counting mass only at the two adjacent layers.
A half-contractive outgoing average gives explicit coefficients. -/
theorem current_stationary_mass_le (Q : E →L[ℝ] F) (m y h : E)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖ / 2)
    (hstat : ⟪y - m, h - y⟫_ℝ + ⟪Q y, Q (h - y)⟫_ℝ = 0) :
    ‖y‖^2 ≤ (9/2 : ℝ) * ‖h‖^2 + 6 * ‖m‖^2 := by
  have he := current_stationary_square Q m y (h - y) hstat
  rw [show y + (h - y) = h by abel] at he
  have htest := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le h m) 2
  have hhalf := pow_le_pow_left₀ (norm_nonneg _) (hQ h) 2
  have hy := pow_le_pow_left₀ (norm_nonneg (y - m + m)) (norm_add_le (y - m) m) 2
  rw [sub_add_cancel] at hy
  nlinarith only [he, htest, hhalf, hy, sq_nonneg (‖h‖ - ‖m‖),
    sq_nonneg (‖y - m‖ - ‖m‖), sq_nonneg ‖h - y‖, sq_nonneg ‖Q (h - y)‖,
    sq_nonneg ‖Q y‖]

/-- The true two-leg incidence bounds the rooted averaged derivative.
The leg marks may be in different transported unitary frames. -/
theorem rooted_two_leg_average_mass_le {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Link 4 (doubleIndex n) → G) (f g : Link 4 n → Cell 4 → G)
    (hf : ∀ l ε, ‖f l ε‖ ≤ ‖U (cellPoint l.1 ε, l.2)‖)
    (hg : ∀ l ε, ‖g l ε‖ ≤ ‖U (cellPoint l.1 ε + step l.2, l.2)‖) :
    (∑ l, ‖(1/16 : ℝ) • ∑ ε, (f l ε + g l ε)‖^2) ≤
      (1/4 : ℝ) * ∑ e, ‖U e‖^2 := by
  let p (l : Link 4 n) (ε : Cell 4) := ‖U (cellPoint l.1 ε, l.2)‖
  let q (l : Link 4 n) (ε : Cell 4) := ‖U (cellPoint l.1 ε + step l.2, l.2)‖
  have hrow (l : Link 4 n) :
      ‖(1/16 : ℝ) • ∑ ε, (f l ε + g l ε)‖^2 ≤
        (1/8 : ℝ) * ∑ ε, (p l ε ^ 2 + q l ε ^ 2) := by
    let a (ε : Cell 4) := p l ε + q l ε
    have hn : ‖(1/16 : ℝ) • ∑ ε, (f l ε + g l ε)‖ ≤ (1/16 : ℝ) * ∑ ε, a ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (norm_sum_le _ _).trans (sum_le_sum (fun ε _ =>
        (norm_add_le _ _).trans (add_le_add (hf l ε) (hg l ε))))
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cell 4)) a (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ] at hc
    have hcard : (Fintype.card (Cell 4) : ℝ) = 16 := by norm_num [Cell]
    rw [hcard] at hc
    have ha : (∑ ε, a ε ^ 2) ≤ 2 * ∑ ε, (p l ε ^ 2 + q l ε ^ 2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro ε _
      dsimp only [a]
      nlinarith only [sq_nonneg (p l ε - q l ε)]
    nlinarith only [hn2, hc, ha]
  have h := sum_le_sum (s := univ) (fun l _ => hrow l)
  rw [← mul_sum] at h
  change _ ≤ (1/8 : ℝ) * (∑ l : Link 4 n, ∑ ε : Cell 4,
    (‖U (cellPoint l.1 ε, l.2)‖^2 + ‖U (cellPoint l.1 ε + step l.2, l.2)‖^2)) at h
  rw [SU2WilsonAveragedRooted.sum_cells_pair n (fun e => ‖U e‖^2)] at h
  simpa only [← mul_assoc, show (1/8 : ℝ) * 2 = 1/4 by norm_num] using h

end CurrentSchur

section IncomingRadii

open MeasureTheory SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedRegional (meanSupport card_meanSupport_le mean_rootedSection_depends)
open SU2WilsonAveragedClassical
  (potential_product_pair_le pairing_quaternion referenceLift_pair path_eq_gaugeFix_pair)
open SU2WilsonAveragedLaplace (History)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedRootMap referenceFamily fullDistance_rootedSection)
open SU2WilsonBlockIntegration (potential potential_bounds)
open WilsonHistoryCollarConcentration

/-- Only the free older coordinates used by the selected ordered paths. -/
def selectedMeanSupport {n : ℕ} (T : Finset (Link 4 n)) : Finset (RootIndex n) :=
  T.biUnion (meanSupport n)

theorem card_selectedMeanSupport_le {n : ℕ} (T : Finset (Link 4 n)) :
    (selectedMeanSupport T).card ≤ 32 * T.card := by
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ 32 (fun l _ => card_meanSupport_le n l)

private lemma sum_mean_alignment_defect_le {n : ℕ} (V : Field n) (u : RootConfig n) :
    (∑ l, (1 - pairing (V l) (mean (rootedSection n V u) l))) ≤
      (1/4 : ℝ) * ∑ i, potential (u i) := by
  let U := rootedSection n V u
  let f (e : Link 4 (doubleIndex n)) := potential (U e * (referenceLift V e)⁻¹)
  have hroot : gaugeFix U = U :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  have hpath (l : Link 4 n) (ε : Cell 4) :
      potential (path U l ε * (V l)⁻¹) ≤
        2 * (f (cellPoint l.1 ε, l.2) + f (cellPoint l.1 ε + step l.2, l.2)) := by
    rw [path_eq_gaugeFix_pair, hroot, ← referenceLift_pair V l.1 ε l.2]
    exact potential_product_pair_le _ _ _ _
  have hmean (l : Link 4 n) :
      1 - pairing (V l) (mean U l) =
        (1/16 : ℝ) * ∑ ε : Cell 4, potential (path U l ε * (V l)⁻¹) := by
    simp only [mean, pairing, inner_smul_right, inner_sum]
    change 1 - (1/16 : ℝ) * (∑ ε : Cell 4, pairing (V l) (quaternion (path U l ε))) = _
    simp only [pairing_quaternion, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    norm_num
    ring
  have hp := sum_le_sum (s := univ) (fun l _ =>
    sum_le_sum (s := univ) (fun ε _ => hpath l ε))
  simp only [← mul_sum] at hp
  rw [sum_cells_pair] at hp
  change _ ≤ 2 * (2 * ∑ e, f e) at hp
  have hf : (∑ e, f e) = ∑ i, potential (u i) := fullDistance_rootedSection n V u
  rw [hf] at hp
  change (∑ l, (1 - pairing (V l) (mean U l))) ≤ _
  simp_rw [hmean]
  rw [← mul_sum]
  linarith only [hp]

/-- Localize the alignment defect, counting both legs of each path.
It holds in the relative rooted chart of any reference field. -/
theorem selected_mean_alignment_defect_le {n : ℕ} (V : Field n) (u : RootConfig n)
    (T : Finset (Link 4 n)) :
    (∑ l ∈ T, (1 - pairing (V l) (mean (rootedSection n V u) l))) ≤
      (1/4 : ℝ) * selectedPotential (selectedMeanSupport T) u := by
  let v (i : RootIndex n) := if i ∈ selectedMeanSupport T then u i else 1
  have hmean (l : Link 4 n) (hl : l ∈ T) :
      mean (rootedSection n V u) l = mean (rootedSection n V v) l := by
    apply mean_rootedSection_depends n V l
    intro i hi
    have hs : i ∈ selectedMeanSupport T := mem_biUnion.mpr ⟨l, hl, hi⟩
    simp only [v, ite_eq_left hs]
  have hpot : (∑ i, potential (v i)) = selectedPotential (selectedMeanSupport T) u := by
    unfold selectedPotential
    rw [← sum_subset (subset_univ (selectedMeanSupport T)) (fun i _ hi => by
      simp only [v, ite_eq_right hi, SU2WilsonAssembly.Periodic.potential_one])]
    exact sum_congr rfl (fun i hi => by simp only [v, ite_eq_left hi])
  calc
    _ = ∑ l ∈ T, (1 - pairing (V l) (mean (rootedSection n V v) l)) :=
      sum_congr rfl (fun l hl => by rw [hmean l hl])
    _ ≤ ∑ l, (1 - pairing (V l) (mean (rootedSection n V v) l)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun l _ _ => sub_nonneg.mpr ((abs_le.mp (abs_pairing_le _ _)).2.trans (norm_mean_le _ l)))
    _ ≤ (1/4 : ℝ) * ∑ i, potential (v i) := sum_mean_alignment_defect_le V v
    _ = _ := by rw [hpot]

theorem mean_chord_sq_le_alignment_defect {n : ℕ} (U : Field (doubleIndex n))
    (v : SU2) (l : Link 4 n) :
    ‖mean U l - quaternion v‖ ^ 2 ≤ 2 * (1 - pairing v (mean U l)) := by
  rw [norm_sub_sq_real, norm_quaternion, one_pow, real_inner_comm]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_mean_le U l) 2
  unfold pairing
  linarith only [hn]

/-- The layer immediately older than current, in a history with at least
two kernels. Extra integrations extend the history on its finer side. -/
def olderField (n : ℕ) : (j : ℕ) → History n (j+1) → Field (doubleIndex (doubleIndex n))
  | 0, H => H.1
  | j+1, H => olderField n j H.2

def olderIndex (n : ℕ) : (j : ℕ) → RootIndex (doubleIndex n) ↪ NoiseIndex n (j+1)
  | 0 => ⟨Sum.inr, Sum.inr_injective⟩
  | j+1 => (olderIndex n j).trans ⟨Sum.inl, Sum.inl_injective⟩

theorem olderField_fixedRootMap (n : ℕ) (V : Field n) :
    ∀ (j : ℕ) (w : NoiseConfig n (j+1)),
      olderField n j (fixedRootMap n (j+1) V w) =
        rootedSection (doubleIndex n) (referenceLift V) (fun i => w (olderIndex n j i))
  | 0, _ => rfl
  | j+1, w => olderField_fixedRootMap n V j (fun i => w (.inl i))

/-- A source bound on the actual relative roots pays any specified
pattern of incoming alignment defects under the same measure. -/
theorem older_alignment_pattern_le_of_source (n j : ℕ) (V : Field n)
    (μ : Measure (NoiseConfig n (j+1))) [IsProbabilityMeasure μ]
    (a h θ : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hsource : ∀ S : Finset (NoiseIndex n (j+1)),
      (∫ w, Real.exp (a * selectedPotential S w) ∂μ) ≤ Real.exp (h * S.card))
    (T : Finset (Link 4 (doubleIndex n))) :
    μ.real {w | ∀ l ∈ T, θ ≤
      1 - pairing (referenceLift V l) (mean (olderField n j (fixedRootMap n (j+1) V w)) l)} ≤
      Real.exp ((32*h - 4*a*θ) * T.card) := by
  let S := (selectedMeanSupport T).map (olderIndex n j)
  let m := 4 * θ * (T.card : ℝ)
  have hsub :
      {w : NoiseConfig n (j+1) |
          ∀ l ∈ T, θ ≤
            1 - pairing (referenceLift V l) (mean (olderField n j (fixedRootMap n (j+1) V w)) l)} ⊆
        {w | m ≤ selectedPotential S w} := by
    intro w hw
    have h := selected_mean_alignment_defect_le (referenceLift V) (fun i => w (olderIndex n j i)) T
    rw [← olderField_fixedRootMap n V j w] at h
    have hcount := sum_le_sum (s := T) (fun l hl => hw l hl)
    have hp : selectedPotential S w =
        selectedPotential (selectedMeanSupport T) (fun i => w (olderIndex n j i)) := by
      unfold selectedPotential S
      rw [Finset.sum_map]
    rw [← hp] at h
    simp only [sum_const, nsmul_eq_mul] at hcount
    change m ≤ selectedPotential S w
    linarith only [h, hcount]
  have hint : Integrable (fun w => Real.exp (a * selectedPotential S w)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (Real.continuous_exp.comp (continuous_const.mul (continuous_selectedPotential S)))
  have hS : (S.card : ℝ) ≤ 32 * T.card := by
    dsimp only [S]
    rw [card_map]
    exact_mod_cast card_selectedMeanSupport_le T
  refine (measureReal_mono hsub).trans ?_
  have hp := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf m ha hint
  unfold _root_.ProbabilityTheory.mgf at hp
  apply hp.trans
  refine (mul_le_mul_of_nonneg_left (hsource S) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left hS hh
  dsimp only [m]
  linarith only [he]

/-- The specified alignment pattern bound for the literal full-Haar
Wilson posterior with thermal retained curvature and thermal pins.
The shell rate and entropy retain their dependence on history depth. -/
theorem pinned_curved_older_alignment_pattern (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (V : Field n)
    (hV : ∀ p, β * SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n (j+1))) (b : NoiseConfig n (j+1))
    (hpin : ∀ i ∈ P, β * potential (b i) ≤ uP)
    (T : Finset (Link 4 (doubleIndex n))) (θ : ℝ) :
    (pinnedLaw n (j+1) β α V P b).real
      {w | ∀ l ∈ T, θ ≤
        1 - pairing (referenceLift V l) (mean (olderField n j (fixedRootMap n (j+1) V w)) l)} ≤
      Real.exp ((32 * max 0 (2 * curvedShellBudget α (j+1) uV uP + 1) -
        4 * β * curvedNoiseSourceRate α (j+1) * θ) * T.card) := by
  have hsource := pinned_curved_local_exponential_moment hα (j+1) hβ huV huP n V hV P b hpin
  have h := older_alignment_pattern_le_of_source n j V (pinnedLaw n (j+1) β α V P b)
    (β * curvedNoiseSourceRate α (j+1)) (max 0 (2 * curvedShellBudget α (j+1) uV uP + 1)) θ
    (mul_nonneg hβ.le (curvedNoiseSourceRate_pos hα _).le) (le_max_left _ _)
    (fun S => (hsource S).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))) T
  convert h using 2
  ring

/-- Selected low incoming radii under the literal full-Haar posterior. -/
theorem pinned_curved_older_radius_pattern (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (V : Field n)
    (hV : ∀ p, β * SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n (j+1))) (b : NoiseConfig n (j+1))
    (hpin : ∀ i ∈ P, β * potential (b i) ≤ uP)
    (T : Finset (Link 4 (doubleIndex n))) :
    (pinnedLaw n (j+1) β α V P b).real
      {w | ∀ l ∈ T, ‖mean (olderField n j (fixedRootMap n (j+1) V w)) l‖ < 3/4} ≤
      Real.exp ((32 * max 0 (2 * curvedShellBudget α (j+1) uV uP + 1) -
        β * curvedNoiseSourceRate α (j+1)) * T.card) := by
  have h := pinned_curved_older_alignment_pattern n j hα hβ huV huP V hV P b hpin T (1/4)
  refine (measureReal_mono ?_).trans (h.trans_eq ?_)
  · intro w hw l hl
    have hpair := (abs_le.mp (abs_pairing_le (referenceLift V l)
      (mean (olderField n j (fixedRootMap n (j+1) V w)) l))).2
    linarith only [hpair, hw l hl]
  · congr 1
    ring

/-- A specified set of incoming centers separated from their reference
links has a joint tail under the exact older marginal. -/
theorem pinned_curved_older_chord_pattern (n j : ℕ) {α β uV uP θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (hθ : 0 ≤ θ)
    (V : Field n) (hV : ∀ p, β * SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n (j+1))) (b : NoiseConfig n (j+1))
    (hpin : ∀ i ∈ P, β * potential (b i) ≤ uP)
    (T : Finset (Link 4 (doubleIndex n))) :
    (pinnedLaw n (j+1) β α V P b).real
      {w | ∀ l ∈ T, θ < ‖mean (olderField n j (fixedRootMap n (j+1) V w)) l -
        quaternion (referenceLift V l)‖} ≤
      Real.exp ((32 * max 0 (2 * curvedShellBudget α (j+1) uV uP + 1) -
        2 * β * curvedNoiseSourceRate α (j+1) * θ^2) * T.card) := by
  have h := pinned_curved_older_alignment_pattern n j hα hβ huV huP V hV P b hpin T (θ^2/2)
  refine (measureReal_mono ?_).trans (h.trans_eq ?_)
  · intro w hw l hl
    have hsq := pow_le_pow_left₀ hθ (hw l hl).le 2
    have hΔ := mean_chord_sq_le_alignment_defect
      (olderField n j (fixedRootMap n (j+1) V w)) (referenceLift V l) l
    change θ^2 / 2 ≤ 1 - pairing (referenceLift V l) _
    linarith only [hsq, hΔ]
  · congr 1
    ring

end IncomingRadii

open MeasureTheory in
/-- Averaging the product of window coefficients only needs a bound on
the probability of each specified defective subfamily. -/
theorem averaged_window_attenuation {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Finset ι) (bad : ι → Set Ω)
    (hbad : ∀ i, MeasurableSet (bad i)) (ε p : ℝ) (hε : 0 ≤ ε)
    (hpattern : ∀ S ⊆ W, μ.real {ω | ∀ i ∈ S, ω ∈ bad i} ≤ p ^ S.card) :
    (∫ ω, ∏ i ∈ W, (ε + (bad i).indicator (1 : Ω → ℝ) ω) ∂μ) ≤ (ε + p) ^ W.card := by
  let B (S : Finset ι) : Set Ω := {ω | ∀ i ∈ S, ω ∈ bad i}
  have hB (S : Finset ι) : MeasurableSet (B S) := by
    have he : B S = ⋂ i ∈ S, bad i := by ext ω; simp [B]
    rw [he]
    exact S.measurableSet_biInter (fun i _ => hbad i)
  have hprod (S : Finset ι) (ω : Ω) :
      (∏ i ∈ S, (bad i).indicator (1 : Ω → ℝ) ω) = (B S).indicator 1 ω := by
    by_cases hω : ω ∈ B S
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      exact prod_eq_one (fun i hi => by rw [Set.indicator_of_mem (hω i hi), Pi.one_apply])
    · obtain ⟨i, hi, hωi⟩ : ∃ i ∈ S, ω ∉ bad i := by
        simpa only [B, Set.mem_ofPred_eq, not_forall, exists_prop] using hω
      rw [Set.indicator_of_notMem hω]
      exact prod_eq_zero hi (Set.indicator_of_notMem hωi _)
  calc
    _ = ∫ ω, ∑ S ∈ W.powerset, ε ^ (W \ S).card * (B S).indicator (1 : Ω → ℝ) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [add_comm ε]
      rw [Finset.prod_add]
      exact sum_congr rfl (fun S _ => by rw [hprod, prod_const, mul_comm])
    _ = ∑ S ∈ W.powerset, ε ^ (W \ S).card * μ.real (B S) := by
      have hI (S : Finset ι) :
          Integrable (fun ω => ε ^ (W \ S).card * (B S).indicator (1 : Ω → ℝ) ω) μ := by
        have hone : Integrable (1 : Ω → ℝ) μ := integrable_const 1
        exact (hone.indicator (hB S)).const_mul _
      rw [integral_finsetSum W.powerset (fun S _ => hI S)]
      exact sum_congr rfl (fun S _ => by
        rw [integral_const_mul, integral_indicator_one (hB S)])
    _ ≤ ∑ S ∈ W.powerset, ε ^ (W \ S).card * p ^ S.card :=
      sum_le_sum (fun S hS =>
        mul_le_mul_of_nonneg_left (hpattern S (mem_powerset.mp hS)) (pow_nonneg hε _))
    _ = (ε + p) ^ W.card := by
      simpa only [prod_const, add_comm p ε, mul_comm] using
        (Finset.prod_add (fun _ : ι => p) (fun _ => ε) W).symm

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines
