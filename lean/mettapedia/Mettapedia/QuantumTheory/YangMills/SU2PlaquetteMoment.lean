import Mettapedia.QuantumTheory.YangMills.SU2TemporalMoment

/-!
# Simultaneous plaquette tests on four-dimensional rectangular tori

Use each axis in turn as time. Every positive plaquette occurs twice.
Averaging the four charged exponents gives a volume-independent estimate
with an explicit logarithmic cost for each tested plaquette.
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

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
