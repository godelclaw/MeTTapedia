import Mettapedia.QuantumTheory.YangMills.SU2BondComparison

/-!
# Simultaneous plaquette tests on four-dimensional rectangular tori

Averaging over choices of time gives a first estimate for half-strength
sources. Restoring one family of planes at a time by reflection gives the
full-strength estimate, including complete deletion on arbitrary masks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2CenteredBlock CenteredConnectors CenteredWords
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open StrongCouplingCrossing (Plane)
open V14HypercubicFDCensus (Hypercubic4)

theorem axis_change {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    {e : Axis → X} {f : Axis → Y} {p : Equiv.Perm Axis} {q : X ≃ Y}
    (ht : Respects ⟨p,fun _ => false⟩ e f q) (β : ℝ) (i : Axis) (a : Y → Axis → ℝ) :
    (∫ U, wilson f β U * Real.exp (axisTest f β (p i) a U)) =
      ∫ U, wilson e β U * Real.exp (axisTest e β i (fun x j => a (q x) (p j)) U) := by
  let h : Hypercubic4 := ⟨p,fun _ => false⟩
  let b (x : X) (j : Axis) := a (q x) (p j)
  have he (V : Field Y SU2) :
      axisTest e β i b (pull h f q V) = axisTest f β (p i) a V := by
    refine Fintype.sum_equiv q _ _ fun x => Fintype.sum_equiv p _ _ fun j => ?_
    have hf : face e (pull h f q V) x (i,false) (j,false) =
        face f V (q x) (p i,false) (p j,false) := by
      unfold h
      simp only [face,ht.read_map,ht _ _]
      rfl
    rw [hf]
  let F (U) := wilson e β U * Real.exp (axisTest e β i b U)
  have hc : Continuous F := by unfold F; fun_prop
  have hm := preserving_pull h f q
  have hi := integral_map (μ := (volume : Measure (Field Y SU2)))
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  refine Eq.trans ?_ hi.symm
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only [F]
  rw [he]
  exact congrArg (fun x => Real.exp (-β*x) * _) (action_pull ht V).symm

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {β : ℝ}

theorem axis_bound (i : Axis) (hn : Even (n i)) (hβ : 0 ≤ β) {a : Box n → Axis → ℝ}
    (ha : ∀ x j, 0 < a x j) (hu : ∀ x j, a x j ≤ 1) (hz : ∀ x, a x i = 1) :
    (∫ U, wilson (unit n) β U * Real.exp (axisTest (unit n) β i a U)) ≤ Z β n := by
  let p := Equiv.swap 0 i
  let r (j : Fin 3) := n (p j.succ)
  have hp : p 0 = i := by simp [p]
  have ht : ∀ j, shape (n i) r j = n (p j) := by
    intro j
    cases j using Fin.cases
    · simp [shape,hp]
    · rfl
  let h : Hypercubic4 := ⟨p,fun _ => false⟩
  let b (x) (j) := a (motion h ht 0 x) (p j)
  have hm := axis_change (p := p) (motion_respects h ht 0) β 0 a
  rw [hp] at hm
  rw [hm,← permute β _ _ p ht,time_first]
  refine (axis_change (p := Equiv.refl _) (join_respects r) β 0 b).le.trans ?_
  exact time_test (basis r) hn hβ (fun _ _ => ha _ _) (fun _ _ => hu _ _)
    (fun x => by simp [b,hp,hz])



private theorem exp_mean (g : Axis → ℝ) :
    4 * Real.exp ((∑ i, g i)/4) ≤ ∑ i, Real.exp (g i) := by
  let m := (∑ i, g i)/4
  have he (i) : Real.exp m * (g i - m + 1) ≤ Real.exp (g i) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos m).le).trans_eq ?_
    rw [←Real.exp_add,add_sub_cancel]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) (fun i _ => he i))
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const]
  simp only [card_univ,CenteredConnectors.Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,m]
  ring

theorem axes_bound (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) {a : Axis → Box n → Axis → ℝ}
    (ha : ∀ i x j, 0 < a i x j) (hu : ∀ i x j, a i x j ≤ 1) (hz : ∀ i x, a i x i = 1) :
    (∫ U, wilson (unit n) β U *
      Real.exp ((∑ i, axisTest (unit n) β i (a i) U)/4)) ≤ Z β n := by
  let w := wilson (unit n) β
  let g (i) := axisTest (unit n) β i (a i)
  have hc (i) : Continuous (g i) := continuous_axisTest ..
  have he (U) : 4 * (w U * Real.exp ((∑ i, g i U)/4)) ≤
      ∑ i, w U * Real.exp (g i U) := by
    rw [←mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exp_mean (fun i => g i U)) (Real.exp_pos _).le
  have hf (i) : Continuous (fun U => w U * Real.exp (g i U)) :=
    w.continuous.mul (hc i).rexp
  have hh := integral_mono (integrable_continuous_fun volume (by fun_prop))
    (integrable_continuous_fun volume (continuous_finsetSum _ (fun i _ => hf i))) he
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_continuous_fun _ (hf i))] at hh
  have hu' := hh.trans (sum_le_sum (fun i _ => axis_bound i (hn i) hβ (ha i) (hu i) (hz i)))
  rw [sum_const,card_univ,show Fintype.card Axis = 4 by decide,nsmul_eq_mul,Nat.cast_ofNat] at hu'
  exact le_of_mul_le_mul_left hu' (by norm_num)

abbrev Square (n : Axis → ℕ) := Box n × Plane 4

def energy (U : Field (Box n) SU2) (p : Square n) : ℝ :=
  potential (face (unit n) U p.1 (p.2.1.1,false) (p.2.1.2,false))

def rates (s : Square n → ℝ) (i : Axis) (x : Box n) (j : Axis) : ℝ :=
  if h : i < j then s (x,⟨(i,j),h⟩)
  else if h : j < i then s (x,⟨(j,i),h⟩) else 1

theorem axis_sum (s : Square n → ℝ) (U : Field (Box n) SU2) :
    (∑ i, axisTest (unit n) β i (rates s i) U) / 4 =
      (∑ p, (1-s p) * β / 2 * energy U p) + ∑ p, 3/4 * Real.log (s p) := by
  let f (x : Box n) (i j : Axis) :=
    (β - rates s i x j * β) * potential (face (unit n) U x (i,false) (j,false)) +
      3/2 * Real.log (rates s i x j)
  have he (x : Box n) (i j : Axis) : rates s j x i = rates s i x j := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [rates,hij,hij.not_gt]
    · rfl
    · simp [rates,hji,hji.not_gt]
  have hs (x i j) : f x j i = f x i j := by
    dsimp only [f]
    rw [he x i j,face_swap (unit n) U x (i,false) (j,false),WilsonBianchi.potential_inverse]
  have hz (x i) : f x i i = 0 := by simp [f,rates]
  change (∑ i, ∑ x, ∑ j, f x i j)/4 = _
  rw [sum_comm,sum_div,←sum_add_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [←ordered_planes _ (hs x) (hz x),mul_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have hp : rates s p.1.1 x p.1.2 = s (x,p) := by
    simp [rates,show p.1.1 < p.1.2 from p.2]
  dsimp only [f,energy]
  rw [hp]
  ring

/-- Independent strengths on every positive plaquette. -/
theorem square_moment (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) {s : Square n → ℝ}
    (hs : ∀ p, 0 < s p) (hu : ∀ p, s p ≤ 1) :
    (∫ U, wilson (unit n) β U *
      Real.exp (∑ p, (1-s p) * β / 2 * energy U p)) ≤
      Z β n * Real.exp (-(∑ p, 3/4 * Real.log (s p))) := by
  have ha (i x j) : 0 < rates s i x j := by
    unfold rates
    split_ifs <;> first | exact hs _ | norm_num
  have hb (i x j) : rates s i x j ≤ 1 := by
    unfold rates
    split_ifs <;> first | exact hu _ | norm_num
  have hh := axes_bound hn hβ ha hb (fun _ _ => by simp [rates])
  simp only [axis_sum,Real.exp_add,←mul_assoc,integral_mul_const] at hh
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact hh

theorem subset_moment (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/2) (S : Finset (Square n)) :
    (∫ U, wilson (unit n) β U * Real.exp (t * β * ∑ p ∈ S, energy U p)) ≤
      Z β n * Real.exp (-(3/4) * S.card * Real.log (1-2*t)) := by
  let s (p : Square n) := if p ∈ S then 1-2*t else 1
  have ha (p) : 0 < s p := by unfold s; split <;> linarith
  have hb (p) : s p ≤ 1 := by unfold s; split <;> linarith
  have hh := square_moment hn hβ ha hb
  have he (U : Field (Box n) SU2) :
      ∑ p, (1 - s p) * β / 2 * energy U p = t * β * ∑ p ∈ S, energy U p := by
    rw [mul_sum,←sum_filter_of_ne (p := fun p => p ∈ S) (by intro p _ hp; by_contra hn; simp [s,hn] at hp)]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun p hp => ?_
    rw [show s p = 1-2*t by simp [s,hp]]
    ring
  have hf : -(∑ p, 3/4 * Real.log (s p)) = -(3/4) * S.card * Real.log (1-2*t) := by
    rw [←sum_filter_of_ne (p := fun p => p ∈ S) (by intro p _ hp; by_contra hn; simp [s,hn] at hp)]
    simp only [filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl (g := fun _ => 3/4 * Real.log (1-2*t)) (fun p hp => by simp [s,hp]),
      sum_const,nsmul_eq_mul]
    ring
  simp_rw [he,hf] at hh
  exact hh

open SU2WilsonAveragedClassical (kernelCorrection)
open BondComparison (mass exponent logFactor)

/-- Undo the individual one-link normalizations. This equality accounts
for the vacuum term even for completely deleted faces. -/
theorem mass_rates (β : ℝ) (s : Square n → ℝ) :
    mass (unit n) (fun x i j => rates s i x j * β) =
      (∫ U, wilson (unit n) β U * Real.exp (∑ p, (1-s p) * β * energy U p)) *
        Real.exp (∑ p, kernelCorrection (s p * β)) := by
  have he (U : Field (Box n) SU2) :
      exponent (unit n) (fun x i j => rates s i x j * β) U =
        (-β * action (unit n) U + ∑ p, (1-s p) * β * energy U p) +
          ∑ p, kernelCorrection (s p * β) := by
    have hu : action (unit n) U = ∑ p, energy U p := by
      rw [Fintype.sum_prod_type,sum_comm]
      rfl
    rw [hu,mul_sum,←sum_add_distrib,←sum_add_distrib,Fintype.sum_prod_type,sum_comm]
    unfold exponent
    refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
    have hp : rates s p.1.1 x p.1.2 = s (x,p) := by
      simp [rates,show p.1.1 < p.1.2 from p.2]
    dsimp only [logFactor,energy]
    rw [hp]
    ring
  unfold mass
  simp_rw [he, Real.exp_add, integral_mul_const]
  rfl

/-- The full plaquette tilt, up to and including deletion. Each face
pays precisely the change in its one-matrix normalizer in the bound. -/
theorem square_moment_exact (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) {s : Square n → ℝ}
    (hs : ∀ p, 0 ≤ s p) (hu : ∀ p, s p ≤ 1) :
    (∫ U, wilson (unit n) β U * Real.exp (∑ p, (1-s p) * β * energy U p)) ≤
      Z β n * Real.exp (∑ p, (kernelCorrection β - kernelCorrection (s p * β))) := by
  have sym (x i j) : rates s j x i * β = rates s i x j * β := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [rates,hij,hij.not_gt]
    · rfl
    · simp [rates,hji,hji.not_gt]
  have low (x i j) : 0 ≤ rates s i x j * β := by
    refine mul_nonneg ?_ hβ
    unfold rates
    split_ifs <;> first | exact hs _ | norm_num
  have high (x i j) : rates s i x j * β ≤ β := by
    refine mul_le_of_le_one_left hβ ?_
    unfold rates
    split_ifs <;> first | exact hu _ | norm_num
  have hh := BondComparison.mass_le hn (B := fun _ _ => β)
    (s := fun x i j => rates s i x j * β) (fun _ _ => rfl) sym (fun _ _ => hβ) low high
  have he : (fun x i j => rates (fun _ : Square n => 1) i x j * β) =
      (fun (_ : Box n) (_ _ : Axis) => β) := by
    funext x i j
    simp [rates]
  rw [mass_rates,←he,mass_rates] at hh
  simp only [sub_self,zero_mul,sum_const_zero,Real.exp_zero,mul_one,one_mul] at hh
  rw [sum_sub_distrib,Real.exp_sub,←mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  exact hh

/-- The coefficient of the logarithm is half the real dimension of
SU(2). The bound is independent of the volume and the arrangement. -/
theorem square_moment_full (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) {s : Square n → ℝ}
    (hs : ∀ p, 0 < s p) (hu : ∀ p, s p ≤ 1) :
    (∫ U, wilson (unit n) β U * Real.exp (∑ p, (1-s p) * β * energy U p)) ≤
      Z β n * Real.exp (∑ p, -(3/2) * Real.log (s p)) := by
  refine (square_moment_exact hn hβ (fun p => (hs p).le) hu).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (positive β n).le
  exact sum_le_sum fun p _ => kernelCorrection_scaled hβ (hs p) (hu p)

/-- A common test on any set of faces. The parameter is the fraction
of the original coupling removed on each tested face. -/
theorem subset_moment_exact (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (S : Finset (Square n)) :
    (∫ U, wilson (unit n) β U * Real.exp (t * β * ∑ p ∈ S, energy U p)) ≤
      Z β n * Real.exp (S.card * (kernelCorrection β - kernelCorrection ((1-t)*β))) := by
  let s (p : Square n) := if p ∈ S then 1-t else 1
  have ha (p) : 0 ≤ s p := by unfold s; split <;> linarith
  have hb (p) : s p ≤ 1 := by unfold s; split <;> linarith
  have hh := square_moment_exact hn hβ ha hb
  have he (U : Field (Box n) SU2) :
      ∑ p, (1 - s p) * β * energy U p = t * β * ∑ p ∈ S, energy U p := by
    rw [mul_sum,←sum_filter_of_ne (p := fun p => p ∈ S) (by intro p _ hp; by_contra hn; simp [s,hn] at hp)]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun p hp => ?_
    simp [s,hp]
  have hf : (∑ p, (kernelCorrection β - kernelCorrection (s p * β))) =
      S.card * (kernelCorrection β - kernelCorrection ((1-t)*β)) := by
    rw [←sum_filter_of_ne (p := fun p => p ∈ S) (by intro p _ hp; by_contra hn; simp [s,hn] at hp)]
    simp only [filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl (g := fun _ => kernelCorrection β - kernelCorrection ((1-t)*β))
      (fun p hp => by simp [s,hp]),sum_const,nsmul_eq_mul]
  simp_rw [he,hf] at hh
  exact hh

theorem subset_moment_full (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (S : Finset (Square n)) :
    (∫ U, wilson (unit n) β U * Real.exp (t * β * ∑ p ∈ S, energy U p)) ≤
      Z β n * Real.exp (-(3/2) * S.card * Real.log (1-t)) := by
  refine (subset_moment_exact hn hβ ht ht'.le S).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (positive β n).le
  rw [mul_comm (-(3/2)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernelCorrection_scaled hβ (sub_pos.mpr ht')
    (sub_le_self 1 ht)) (Nat.cast_nonneg _)

/-- Removing arbitrary faces from the action costs at most one
inverse one-link Laplace transform per removed face. -/
theorem deletion (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) (S : Finset (Square n)) :
    (∫ U, wilson (unit n) β U * Real.exp (β * ∑ p ∈ S, energy U p)) ≤
      Z β n * Real.exp (S.card * kernelCorrection β) := by
  have hz : kernelCorrection 0 = 0 := by
    simp [kernelCorrection,SU2WilsonAveragedKernel.Z,SU2WilsonAveragedKernel.weight]
  simpa only [one_mul,sub_self,zero_mul,hz,sub_zero] using
    subset_moment_exact hn hβ zero_le_one le_rfl S

theorem kernelCorrection_log_bound (hβ : 0 ≤ β) :
    kernelCorrection β ≤ 2 + 3/2 * Real.log (1+β) := by
  have hp : 0 < 1+β := by linarith
  have ha : 0 < (1+β)⁻¹ := inv_pos.mpr hp
  have hu : (1+β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he := kernelCorrection_scaled hβ ha hu
  rw [Real.log_inv] at he
  have ht := SU2WilsonAveragedClassical.laplace_lower ((1+β)⁻¹ * β) (mul_nonneg ha.le hβ)
  have hl := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hl
  have hk : (1+β)⁻¹ * β ≤ 1 := by rw [inv_mul_le_iff₀ hp]; linarith
  rw [SU2WilsonAveragedClassical.kernelCorrection_eq_neg_log_laplace ((1+β)⁻¹ * β)] at he
  linarith only [hk,hl,he]

theorem deletion_bound (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) (S : Finset (Square n)) :
    (∫ U, wilson (unit n) β U * Real.exp (β * ∑ p ∈ S, energy U p)) ≤
      Z β n * Real.exp (S.card * (2 + 3/2 * Real.log (1+β))) := by
  refine (deletion hn hβ S).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (positive β n).le
  exact mul_le_mul_of_nonneg_left (kernelCorrection_log_bound hβ) (Nat.cast_nonneg _)

open SU2WilsonAveragedKernel (rho rho_pos integral_rho)

/-- Interpolation between a normalized face and the constant density.
No lower bound on the coupling is needed. -/
theorem kernelCorrection_fraction (β : ℝ) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    a * kernelCorrection β ≤ kernelCorrection (a*β) := by
  let c := Real.exp (a * kernelCorrection β - kernelCorrection (a*β))
  have hi (s : ℝ) : Integrable (rho s 1) volume :=
    .of_integral_ne_zero (by rw [integral_rho]; norm_num)
  have he (u : SU2) : c * rho (a*β) 1 u ≤ a * rho β 1 u + (1-a) := by
    have hv := convexOn_exp.2 (Set.mem_univ (Real.log (rho β 1 u))) (Set.mem_univ 0)
      ha (sub_nonneg.mpr hu) (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,
      Real.exp_log (rho_pos ..)] at hv
    refine le_trans (le_of_eq ?_) hv
    unfold c
    conv_lhs => rhs; rw [← Real.exp_log (rho_pos (a*β) 1 u)]
    rw [← Real.exp_add,log_rho,log_rho]
    congr 1
    ring
  have hh := integral_mono ((hi (a*β)).const_mul c)
    (((hi β).const_mul a).add (integrable_const (1-a))) he
  simp only [Pi.add_apply,integral_add ((hi β).const_mul a) (integrable_const (1-a)),
    integral_const_mul,integral_rho,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  exact sub_nonpos.mp (Real.exp_le_one_iff.mp
    (show c ≤ 1 from hh.trans_eq (by ring)))

/-- Fractional removal from a general deterministic mask has cost at most
its total removed fraction times the full one-face deletion cost. -/
theorem weighted_deletion (hn : ∀ i, Even (n i)) (hβ : 0 ≤ β) {b : Square n → ℝ}
    (hb : ∀ p, 0 ≤ b p) (hu : ∀ p, b p ≤ 1) :
    (∫ U, wilson (unit n) β U * Real.exp (∑ p, b p * β * energy U p)) ≤
      Z β n * Real.exp ((∑ p, b p) * kernelCorrection β) := by
  have hh := square_moment_exact hn hβ (s := fun p => 1-b p)
    (fun p => sub_nonneg.mpr (hu p)) (fun p => sub_le_self 1 (hb p))
  simp only [sub_sub_cancel] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (positive β n).le)
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  linarith only [kernelCorrection_fraction β (sub_nonneg.mpr (hu p)) (sub_le_self 1 (hb p))]

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
