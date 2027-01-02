import Mettapedia.QuantumTheory.YangMills.WilsonRegeneratedCost
import Mettapedia.QuantumTheory.YangMills.WilsonCubeCompetition

/-!
# Shared cost of consecutive plaquette stars

A reversed link on each of two complementary branches of the ordered
connectors can erase the next kernel center. Two outgoing directions
can have this property at the same vertex. This section checks the path
identities and the arithmetic of the reserve test. The compact lift
and the passage from one cube to the full density are analytic estimates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonSharedDefect

open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonDyadicGeometry
open MaxwellAveragedBlock StrongCouplingCrossing SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedKernel SU2WilsonAveragedClassical
open WilsonRepeatedExtraction WilsonCollectiveResponse

variable {n : ℕ}

def reversed (a : SU2) (J : Finset (Fin 4)) : Field (doubleIndex n) :=
  fun l => if l.2 = 1 ∧ (l.1 = 0 ∨
    ∃ j ∈ J, l.1 = doubleSite (step j : Site 4 n) + step 0) then a else 1

private lemma nonzero (i : Fin 4) : (step i : Site 4 n) ≠ 0 := by
  intro h
  have hc := congrFun h i
  simp [step] at hc
  have : Fact (1 < n+3) := ⟨by omega⟩
  exact one_ne_zero hc

private lemma even_ne (x y : Site 4 n) :
    doubleSite x ≠ doubleSite y + step 0 := by
  intro h
  have hh : (doubleSite x 0).val = (doubleSite y 0 + 1).val := by
    simpa [step] using congrArg ZMod.val (congrFun h 0)
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < doubleIndex n+3)]
    at hh
  simp only [doubleSite,val_doubleCoordinate] at hh
  have := (y 0).val_lt
  dsimp [doubleIndex] at hh
  rw [Nat.mod_eq_of_lt (by omega)] at hh
  omega

private lemma vertices (a : SU2) (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    reversed a J ((0 : Site 4 (doubleIndex n)),1) = a ∧
    reversed a J ((step 0 : Site 4 (doubleIndex n)),1) = 1 ∧
    reversed a J (doubleSite (step j : Site 4 n),1) = 1 ∧
    reversed a J (doubleSite (step j : Site 4 n) + step 0,1) = a := by
  have h₀ : doubleSite (0 : Site 4 n) = 0 := by ext; simp [doubleSite]
  have h₁ (k : Fin 4) : doubleSite (step k : Site 4 n) ≠ 0 := by
    rw [← h₀]
    exact fun e => nonzero _ (doubleSite_injective e)
  have he (k : Fin 4) : (step 0 : Site 4 (doubleIndex n)) ≠
      doubleSite (step k : Site 4 n) + step 0 := by
    intro h
    exact h₁ k (add_right_cancel (h.symm.trans (zero_add _).symm))
  refine ⟨by simp [reversed],?_,?_,?_⟩
  · simp [reversed,nonzero,he,-doubleSite_step]
  · simp [reversed,h₁,even_ne,-doubleSite_step]
  · exact ite_eq_left ⟨rfl,Or.inr ⟨j,hj,rfl⟩⟩

/-- Only links in direction one have a sign. -/
private lemma off (a : SU2) (J : Finset (Fin 4)) (x : Site 4 (doubleIndex n))
    (i : Fin 4) (hi : i ≠ 1) : reversed a J (x,i) = 1 := ite_eq_right fun h => hi h.1

theorem reversed_path (a : SU2) (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J)
    (hj' : j ≠ 1) (ha : quaternion a = -1) (ξ : Cell 4) :
    path (reversed a J) ((0,j) : Link 4 n) ξ = if ξ 1 = 1 then a else 1 := by
  have hi : a⁻¹ = a := by
    apply quaternion_injective
    rw [quaternion_inv,ha]
    simp
  have h₀ : doubleSite (0 : Site 4 n) = 0 := by ext; simp [doubleSite]
  obtain ⟨hu,hv,hw,hz⟩ := vertices (n:=n) a J j hj
  unfold path connector
  simp only [zero_add,off a J _ j hj']
  by_cases h : ξ 0 = 1 <;> by_cases k : ξ 1 = 1 <;> by_cases m : ξ 2 = 1 <;>
    by_cases v : ξ 3 = 1 <;>
    simp [-doubleSite_step,directions,h,k,m,v,walk,h₀,hu,hv,hw,hz,hi,
      off a J _ 0 (by decide),off a J _ 2 (by decide),off a J _ 3 (by decide)]

theorem reversed_mean (a : SU2) (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J)
    (hj' : j ≠ 1) (ha : quaternion a = -1) :
    mean (reversed a J) ((0,j) : Link 4 n) = 0 := by
  have hc : (univ.filter (fun ξ : Cell 4 => ξ 1 = 1)).card = 8 := by decide
  have hq (ξ : Cell 4) : quaternion (path (reversed a J) ((0,j) : Link 4 n) ξ) =
      (1:ℍ) - (if ξ 1 = 1 then 2 else 0) := by
    rw [reversed_path a J j hj hj' ha]
    split <;> simp [ha]
    norm_num
  rw [mean]
  simp_rw [hq]
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,hc,card_univ,
    show Fintype.card (Cell 4) = 16 by simp [Cell]]
  rw [show (2:ℍ) = 1 + 1 by norm_num]
  module

theorem free_pair (a : SU2) (ha : quaternion a = -1) (s : ℝ) (u v : SU2) :
    rho s (mean (reversed a {2,3}) ((0,2) : Link 4 n)) u = 1 ∧
    rho s (mean (reversed a {2,3}) ((0,3) : Link 4 n)) v = 1 := by
  rw [reversed_mean _ _ 2 (by decide) (by decide) ha,
    reversed_mean _ _ 3 (by decide) (by decide) ha]
  simp

/-- An unrelated rotation on the same pair does not change this
kernel density. No commutation of either assignment is used. -/
theorem density_free {V : Field (doubleIndex n)} {J : Finset (Link 4 n)}
    (h : ∀ l ∈ J, mean V l = 0) (s : ℝ) (W W' : Field n)
    (he : ∀ l ∉ J, W l = W' l) :
    density n s (W,V) = density n s (W',V) := by
  apply prod_congr rfl
  intro l _
  change rho s (mean V l) (W l) = rho s (mean V l) (W' l)
  by_cases hl : l ∈ J
  · simp [h l hl]
  rw [he l hl]

/-- At the interference witness that same amount exceeds the
residual, even if only one coarse face is charged. -/
theorem quintic_shared {y E D : ℝ} (hy : 199/100 ≤ y)
    (hh : E-D ≤ 4/10000) : E + 8/10000 < D + y^5/25000 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 199/100) hy 5
  linarith only [hp,hh]

open SU2WilsonAssembly.ScaleTwo (plaquetteAction)
open WilsonCollectiveResponse.ScoreProfile (History)

/-- A separate test would accept this quintic everywhere, with
room even when all second faces are requested. -/
theorem quintic_all (B : Faces n) (W : Field n) (ω : History n) :
    ∑ p ∈ B, (plaquetteAction p W)^5/25000 ≤ 37/100 * First.total W ω := by
  have h := First.later_energy B W ω
  have he (p : Plaquette 4 n) : (plaquetteAction p W)^5/25000 ≤
      16/25000 * plaquetteAction p W := by
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    have hp := SU2WilsonBlockIntegration.potential_bounds (WilsonHolonomyMarginal.loop p W)
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1 hp.2 4) hp.1
    unfold WilsonHolonomyMarginal.loop at ht
    linarith only [ht]
  have hn : 0 ≤ ∑ p ∈ B, plaquetteAction p W := sum_nonneg fun p _ => by
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    exact (SU2WilsonBlockIntegration.potential_bounds _).1
  refine (sum_le_sum (s:=B) (fun p _ => he p)).trans ?_
  rw [← mul_sum]
  linarith only [h,hn]

open WilsonCollectiveResponse.LocalRetention

/-- Continuity of the constrained lift cost permits changing unmarked
links to fill the first allowance. The tuned cost can include every
link of the torus. -/
theorem tune (V : ℝ → Field n) (hV : Continuous V) (J : Finset (Item n))
    (Y : ℝ) (hl : liftPrice J (V 0) ≤ Y) (hu : Y ≤ liftPrice J (V 1)) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, liftPrice J (V t) = Y :=
  intermediate_value_Icc zero_le_one ((liftPrice J).continuous.comp hV).continuousOn
    ⟨hl,hu⟩

/-- A finite-volume version of the crossing test. Each cube in the
finite set I nearly sees the full price Y. Outside I no mark is present.
The logarithmic scores and the actual positive-part correction are
evaluated at the same field V. -/
theorem tuned_cost (f : First n) (hf : 0 ≤ f.β)
    (V : Field (doubleIndex n)) (I : Finset (Site 4 (doubleIndex n)))
    (Y : ℝ) (hy : Y ≤ 24)
    (ht : value f.β f.incoming f.marked V = f.β*Y)
    (hi : (I.card:ℝ) * f.share ≤ 100001/100000)
    (ho : ∀ x ∉ I, f.marked ∩ (f.box x).faces = ∅)
    (hc : ∀ x ∈ I, Y - 1/1000000 ≤ liftPrice (f.box x).items V)
    (hr : ∀ x ∈ I, value f.β f.incoming (f.marked ∩ (f.box x).faces) V ≤
      f.β*(Y+1/1000000)) :
    f.β*Y - f.debit V ≤ 4/10000*f.β := by
  have hn : 0 ≤ f.share := by unfold First.share; positivity
  let c x := correction (f.box x) f.β f.incoming f.marked V
  have he : f.β*Y - f.debit V = ∑ x ∈ I, f.share*c x := by
    simp only [First.debit,ContinuousMap.sub_apply,ht,retained,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,sub_sub_cancel]
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hu := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 199997/200000) hf)
      (liftPrice_nonneg (f.box x).items V)
    simp only [c,correction,ContinuousMap.coe_mk,ho x hx,value,sum_empty,zero_sub]
    rw [max_eq_right (neg_nonpos.mpr hu)]
    ring
  have hp (x) (hx : x ∈ I) : c x ≤ 39/100000*f.β := by
    have hb := mul_le_mul_of_nonneg_left (hc x hx) hf
    have hm := mul_le_mul_of_nonneg_left hy hf
    change 21/20 * max (value f.β f.incoming (f.marked ∩ (f.box x).faces) V -
      199997/200000*f.β*liftPrice (f.box x).items V) 0 ≤ _
    rcases le_total (value f.β f.incoming (f.marked ∩ (f.box x).faces) V -
        199997/200000*f.β*liftPrice (f.box x).items V) 0 with h|h
    · rw [max_eq_right h]; linarith only [hf]
    rw [max_eq_left h]
    linarith only [hb,hm,hr x hx,hf]
  rw [he]
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hp x hx) hn).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hi hf,hf]

/-- The same charge fails on a history that has already spent the
first allowance. This comparison uses the actual first correction. -/
theorem reset_overdraw (f : First n) (W : Field n) (ω : History n)
    (hβ : 0 < f.β) (p : Plaquette 4 n)
    (h : f.adjustedCost 1 W ω ≤ f.β * (4/10000))
    (hy : 199/100 ≤ plaquetteAction p W) :
    f.β*First.total W ω + 8/10000*f.β <
      f.debit ω.2 + f.β*((plaquetteAction p W)^5/25000) := by
  simp only [First.adjustedCost,one_mul] at h
  have hh : First.total W ω - f.debit ω.2 / f.β ≤ 4/10000 := by
    field_simp
    linarith only [h]
  have he := quintic_shared hy hh
  field_simp at he
  linarith only [he]
end Mettapedia.QuantumTheory.YangMills.WilsonSharedDefect
