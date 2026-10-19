import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedAnchors

/-!
# Conditional Maxwell estimates for common-endpoint averaging

Coordinate-path gauge fixing vanishes at every coarse anchor. The rooted
field is a full-cell odd-link lift plus a local curl remainder. This gives
volume-independent control for the anchored full-cell block.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedGap
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock

variable {n : ℕ}

def mass {n : ℕ} (A : Link 4 n → ℝ) : ℝ := ∑ l, A l ^ 2

lemma mass_nonneg {n : ℕ} (A : Link 4 n → ℝ) : 0 ≤ mass A := sum_nonneg fun _ _ => sq_nonneg _

def rooted {V : Type*} [AddCommGroup V] (A : Link 4 (doubleIndex n) → V) : Link 4 (doubleIndex n) → V :=
  A-gradient (gaugePotential A)

def block (A : Link 4 (doubleIndex n) → ℝ) : Link 4 n → ℝ :=
  MaxwellAveragedBlock.block (rooted A)

def fluctuation (A : Link 4 (doubleIndex n) → ℝ) : Link 4 (doubleIndex n) → ℝ :=
  rooted A-MaxwellAveragedBlock.lift (linearBlock A)

lemma embed_corner_eq_cellPoint (y : Site 4 n) (b : Cell.Corner) :
    embed y (Cell.corner b) = MaxwellAveragedBlock.cellPoint y b := by
  funext i
  change doubleCoordinate n (y i)+(Cell.corner b i).val =
    doubleCoordinate n (y i)+(b i).val
  rw [Cell.corner_apply]

lemma lift_embed (B : Link 4 n → ℝ) (y : Site 4 n) (b : Cell.Corner) (μ : Fin 4) :
    MaxwellAveragedBlock.lift B (embed y (Cell.corner b),μ) =
      if b μ=1 then B (y,μ) else 0 := by
  rw [embed_corner_eq_cellPoint]
  have hp : (MaxwellAveragedBlock.cellPoint y b μ).val % 2 = (b μ).val := by
    rw [MaxwellAveragedBlock.val_cellPoint]
    have h := (b μ).isLt
    omega
  simp only [MaxwellAveragedBlock.lift,hp,MaxwellAveragedBlock.halfLink_cellPoint]
  by_cases h : b μ=1 <;> simp_all [Fin.ext_iff]

lemma fluctuation_cell (A : Link 4 (doubleIndex n) → ℝ) (y : Site 4 n)
    (b : Cell.Corner) (μ : Fin 4) :
    fluctuation A (embed y (Cell.corner b),μ) =
      ∑ ν : Fin 4, ∑ j : Fin 2, Cell.term (cellField A y) b μ ν j := by
  have hlt : (Cell.corner b μ).val < 2 := by rw [Cell.corner_apply]; exact (b μ).isLt
  have h := Cell.path_identity (cellField A y) b μ
  rw [cellField_block] at h
  change A (embed y (Cell.corner b),μ) -
    (gaugePotential A (embed y (Cell.corner b)+step μ) - gaugePotential A (embed y (Cell.corner b))) -
      MaxwellAveragedBlock.lift (linearBlock A) (embed y (Cell.corner b),μ) = _
  rw [← embed_next y (Cell.corner b) μ hlt,gaugePotential_embed,gaugePotential_embed,lift_embed]
  change cellField A y (Cell.corner b) μ -
    (Cell.potential (cellField A y) (Cell.next (Cell.corner b) μ)-Cell.potential (cellField A y) (Cell.corner b)) -
      (if b μ=1 then linearBlock A (y,μ) else 0) = _
  linarith

lemma sum_fluctuation_cell_le (A : Link 4 (doubleIndex n) → ℝ) (b : Cell.Corner) (μ : Fin 4) :
    (∑ y : Site 4 n, fluctuation A (embed y (Cell.corner b),μ)^2) ≤ 64*curlEnergy A := by
  have hp (y : Site 4 n) : fluctuation A (embed y (Cell.corner b),μ)^2 ≤
      8 * ∑ ν : Fin 4, ∑ j : Fin 2, Cell.term (cellField A y) b μ ν j ^ 2 := by
    rw [fluctuation_cell]
    simpa only [Fintype.sum_prod_type,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat,show (4:ℝ)*2=8 by norm_num] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p : Fin 4 × Fin 2 => Cell.term (cellField A y) b μ p.1 p.2)
  calc
    _ ≤ ∑ y : Site 4 n, 8 * ∑ ν : Fin 4, ∑ j : Fin 2, Cell.term (cellField A y) b μ ν j ^ 2 :=
      sum_le_sum fun y _ => hp y
    _ = 8 * ∑ ν : Fin 4, ∑ j : Fin 2, ∑ y : Site 4 n, Cell.term (cellField A y) b μ ν j ^ 2 := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro ν _
      rw [sum_comm]
    _ ≤ 8 * ∑ _ν : Fin 4, ∑ _j : Fin 2, curlEnergy A := by
      gcongr with ν _ j _
      exact sum_term_sq_le A b μ ν j
    _ = _ := by simp; ring

theorem mass_fluctuation_le (A : Link 4 (doubleIndex n) → ℝ) :
    mass (fluctuation A) ≤ 4096*curlEnergy A := by
  unfold mass
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk]
  rw [sum_comm]
  calc
    _ = ∑ b : Cell.Corner, ∑ μ : Fin 4, ∑ y : Site 4 n, fluctuation A (embed y (Cell.corner b),μ)^2 := by
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ ≤ ∑ _b : Cell.Corner, ∑ _μ : Fin 4, 64*curlEnergy A := by
      gcongr with b _ μ _
      exact sum_fluctuation_cell_le A b μ
    _ = _ := by norm_num [Fintype.card_fun]; ring

lemma lift_cellPoint (B : Link 4 n → ℝ) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) (μ : Fin 4) :
    MaxwellAveragedBlock.lift B (MaxwellAveragedBlock.cellPoint x ε,μ) =
      if ε μ=1 then B (x,μ) else 0 := by
  rw [← embed_corner_eq_cellPoint]
  exact lift_embed B x ε μ

theorem mass_lift (B : Link 4 n → ℝ) : mass (MaxwellAveragedBlock.lift B) = 8*mass B := by
  have hc (μ : Fin 4) : ((univ : Finset (MaxwellAveragedBlock.Cell 4)).filter (fun ε => ε μ=1)).card = 8 := by
    fin_cases μ <;> decide
  have hp (x : Site 4 n) (μ : Fin 4) :
      (∑ ε : MaxwellAveragedBlock.Cell 4, MaxwellAveragedBlock.lift B (MaxwellAveragedBlock.cellPoint x ε,μ)^2) =
        8*B (x,μ)^2 := by
    simp_rw [lift_cellPoint]
    simp only [ite_pow,zero_pow (by decide : (2:ℕ)≠0)]
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat]
  unfold mass
  rw [Fintype.sum_prod_type,← MaxwellAveragedBlock.sum_cells (fun z => ∑ μ : Fin 4, MaxwellAveragedBlock.lift B (z,μ)^2)]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  simp_rw [hp,← mul_sum]
  rw [Fintype.sum_prod_type]

lemma block_point_sq_le (A : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) (μ : Fin 4) :
    MaxwellAveragedBlock.block A (x,μ)^2 ≤ (1/8:ℝ) *
      ∑ ε : MaxwellAveragedBlock.Cell 4,
        (A (MaxwellAveragedBlock.cellPoint x ε,μ)^2 + A (MaxwellAveragedBlock.cellPoint x ε+step μ,μ)^2) := by
  let f : MaxwellAveragedBlock.Cell 4 × Fin 2 → ℝ := fun p =>
    if p.2=0 then A (MaxwellAveragedBlock.cellPoint x p.1,μ) else
      A (MaxwellAveragedBlock.cellPoint x p.1+step μ,μ)
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have hc : Fintype.card (MaxwellAveragedBlock.Cell 4 × Fin 2) = 32 := by norm_num [MaxwellAveragedBlock.Cell]
  rw [card_univ,hc] at h
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,f,Fin.isValue,ite_true,show (1:Fin 2)≠0 by decide,ite_false,
    Nat.cast_ofNat] at h
  change ((1/16:ℝ) * ∑ ε : MaxwellAveragedBlock.Cell 4,
    (A (MaxwellAveragedBlock.cellPoint x ε,μ)+A (MaxwellAveragedBlock.cellPoint x ε+step μ,μ)))^2 ≤ _
  nlinarith

/-- Counting norms include the geometric volume factor in dimension four. -/
theorem mass_block_le (A : Link 4 (doubleIndex n) → ℝ) :
    mass (MaxwellAveragedBlock.block A) ≤ (1/4:ℝ)*mass A := by
  have hp (μ : Fin 4) : (∑ x : Site 4 n, MaxwellAveragedBlock.block A (x,μ)^2) ≤
      (1/4:ℝ) * ∑ z : Site 4 (doubleIndex n), A (z,μ)^2 := by
    calc
      _ ≤ ∑ x : Site 4 n, (1/8:ℝ) * ∑ ε : MaxwellAveragedBlock.Cell 4,
          (A (MaxwellAveragedBlock.cellPoint x ε,μ)^2 + A (MaxwellAveragedBlock.cellPoint x ε+step μ,μ)^2) :=
        sum_le_sum fun x _ => block_point_sq_le A x μ
      _ = _ := by
        rw [← mul_sum]
        simp_rw [sum_add_distrib]
        rw [MaxwellAveragedBlock.sum_cells (fun z => A (z,μ)^2),
          MaxwellAveragedBlock.sum_cells_shift (fun z => A (z,μ)^2) (step μ)]
        ring
  unfold mass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := univ) (t := (univ : Finset (Fin 4))),mul_sum]
  exact sum_le_sum fun μ _ => hp μ

lemma mass_add_le {k : ℕ} (A B : Link 4 k → ℝ) : mass (A+B) ≤ 2*mass A+2*mass B := by
  calc
    _ ≤ ∑ l, (2*A l^2+2*B l^2) := by
      apply sum_le_sum
      intro l _
      change (A l+B l)^2 ≤ _
      nlinarith [sq_nonneg (A l-B l)]
    _ = _ := by simp only [mass,sum_add_distrib,← mul_sum]

lemma mass_sub_le {k : ℕ} (A B : Link 4 k → ℝ) : mass (A-B) ≤ 2*mass A+2*mass B := by
  have h := mass_add_le A (-B)
  simpa only [sub_eq_add_neg,mass,Pi.neg_apply,neg_sq] using h

theorem rooted_eq_lift_add (A : Link 4 (doubleIndex n) → ℝ) :
    rooted A = MaxwellAveragedBlock.lift (linearBlock A)+fluctuation A := by
  funext l
  change rooted A l = MaxwellAveragedBlock.lift (linearBlock A) l +
    (rooted A l-MaxwellAveragedBlock.lift (linearBlock A) l)
  ring

theorem block_eq (A : Link 4 (doubleIndex n) → ℝ) :
    block A = linearBlock A+MaxwellAveragedBlock.block (fluctuation A) := by
  rw [block,rooted_eq_lift_add,MaxwellAveragedAnchors.block_add,MaxwellAveragedBlock.block_lift]

/-- The rooted representative is paid by Maxwell energy and the actual
anchored average, with constants before the lattice volume. -/
theorem mass_rooted_le (A : Link 4 (doubleIndex n) → ℝ) :
    mass (rooted A) ≤ 40960*curlEnergy A+32*mass (block A) := by
  have ht := mass_fluctuation_le A
  have hq := mass_block_le (fluctuation A)
  have he : linearBlock A = block A-MaxwellAveragedBlock.block (fluctuation A) := by
    rw [block_eq]
    funext l
    change linearBlock A l =
      (linearBlock A l+MaxwellAveragedBlock.block (fluctuation A) l)-MaxwellAveragedBlock.block (fluctuation A) l
    ring
  have hb : mass (linearBlock A) ≤ 2*mass (block A)+2*mass (MaxwellAveragedBlock.block (fluctuation A)) := by
    rw [he]
    exact mass_sub_le _ _
  have hr := mass_add_le (MaxwellAveragedBlock.lift (linearBlock A)) (fluctuation A)
  rw [← rooted_eq_lift_add,mass_lift] at hr
  linarith

theorem quotient_sq_le (A : Link 4 (doubleIndex n) → ℝ) :
    (Metric.infDist (WithLp.toLp 2 A) (gaugeSubspace n : Set (LinkSpace n)))^2 ≤
      40960*curlEnergy A+32*mass (block A) := by
  let g : LinkSpace n := WithLp.toLp 2 (gradient (gaugePotential A))
  have hg : g ∈ gaugeSubspace n := gradient_mem_gaugeSubspace _ (gaugePotential_fiberGauge A)
  have hd : Metric.infDist (WithLp.toLp 2 A) (gaugeSubspace n : Set (LinkSpace n)) ≤
      ‖WithLp.toLp 2 A-g‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 A) hg
  have hs := (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr hd
  have hn : ‖WithLp.toLp 2 A-g‖^2=mass (rooted A) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hn] at hs
  exact hs.trans (mass_rooted_le A)

def gapRate (α : ℝ) : ℝ := min 1 α/40960

theorem gapRate_pos {α : ℝ} (hα : 0 < α) : 0 < gapRate α := by
  exact div_pos (lt_min (by norm_num) hα) (by norm_num)

/-- Volume-independent gap of the conditional Maxwell plus block penalty. -/
theorem uniform_conditional_gap {α : ℝ} (hα : 0 < α) (A : Link 4 (doubleIndex n) → ℝ) :
    gapRate α * (Metric.infDist (WithLp.toLp 2 A) (gaugeSubspace n : Set (LinkSpace n)))^2 ≤
      curlEnergy A+α*mass (block A) := by
  have hd := quotient_sq_le A
  have hc : 0 ≤ min 1 α := (lt_min (by norm_num) hα).le
  have hce : min 1 α*curlEnergy A ≤ curlEnergy A := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left (1:ℝ) α)) (curlEnergy_nonneg A)]
  have hcm : (min 1 α)*(32/40960:ℝ) ≤ α := by
    have h1 := min_le_right (1:ℝ) α
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hcm (mass_nonneg (block A))
  have h := mul_le_mul_of_nonneg_left hd (div_nonneg hc (by norm_num : (0:ℝ)≤40960))
  unfold gapRate
  nlinarith

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedGap
