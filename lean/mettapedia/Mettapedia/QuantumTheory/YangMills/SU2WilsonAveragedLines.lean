import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows

/-!
# Axial conditional chains of the averaged Wilson kernel

With the older and retained fields fixed, each current incoming factor is
a single-link factor. Each rooted outgoing row has two adjacent cells of
links in one direction and one transverse line. The corresponding Gaussian
crossing elimination keeps the exact rank-one outgoing stiffness.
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
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines
