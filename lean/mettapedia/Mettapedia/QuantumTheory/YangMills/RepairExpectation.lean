import Mettapedia.QuantumTheory.YangMills.RepairEvolution
import Mettapedia.QuantumTheory.YangMills.RepairContours

/-!
# Curvature charges on the normalized Wilson trajectory

At zero tilt the averaged transfers recover the observable law for the
actual evolution, including its changes of predictor. A moving window
charges the original field before averaging the tilted kernel. The input
charge is independent of the branch only for the compensated estimate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open Evolution
open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]

abbrev layer (b : Bool) (s : ℝ) : Layer :=
  ⟨k,s,if b then .repair D.T D.m D.R (by have := D.collar; omega) D.separate else .ordinary⟩

def layers (test : ℕ → Bool) : List ℝ → List Layer
  | [] => []
  | s::r => D.layer (test r.length) s :: layers test r

variable (F : C(Config n,ℝ)) (b : Bool) (s : ℝ)

theorem branch_integral (c : Test.Draw (dilate k n)) (U : Config (dilate k n)) :
    D.transfer F true c s 0 U =
      ∫ V, D.T.branch D.m D.R (SU2CenteredBlock.rectangle k n) s c (V,U) * F V := by
  let B := SU2CenteredBlock.rectangle k n
  change _ = ∫ V, (∑ A, D.T.prob U A * B.density s (V,D.replaced c A U)) * F V
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · simp only [transfer,↓reduceIte,ContinuousMap.coe_mk,zero_mul,Real.exp_zero,one_mul,
      integral_const_mul]
    rfl
  · intro A _
    exact integrable_continuous_fun _ (continuous_const.mul
      (((B.density s).continuous.comp (continuous_id.prodMk continuous_const)).mul F.continuous))

theorem average_integral (U : Config (dilate k n)) :
    drawAverage (fun c => D.transfer F b c s 0) U =
      ∫ V, (transition n (D.layer b s)).density (V,U) * F V := by
  cases b with
  | false =>
    change drawAverage (fun _ => (SU2CenteredBlock.rectangle k n).forward s F) U = _
    rw [drawAverage_const]
    rfl
  | true =>
    let B := SU2CenteredBlock.rectangle k n
    change (Fintype.card (Test.Draw (dilate k n)) : ℝ)⁻¹ *
        (∑ c, D.transfer F true c s 0 U) =
      ∫ V, ((Fintype.card (Test.Draw (dilate k n)) : ℝ)⁻¹ *
        ∑ c, D.T.branch D.m D.R B s c (V,U)) * F V
    simp_rw [mul_assoc, sum_mul,D.branch_integral]
    rw [integral_const_mul,integral_finsetSum]
    intro c _
    exact integrable_continuous_fun _
      (((D.T.branch D.m D.R B s c).continuous.comp (continuous_id.prodMk continuous_const)).mul
        F.continuous)

theorem average_weighted (I : Finset (Box (dilate k n))) (G : Finset (Box n))
    (t : ℝ) (U : Config (dilate k n)) :
    drawAverage (fun c => D.weighted I G F b c s t) U =
      Real.exp (t * D.flux I G b U - logPrice G) *
        ∫ V, (transition n (D.layer b s)).density (V,U) * F V := by
  rw [← D.average_integral]
  let c := (Fintype.card (Test.Draw (dilate k n)) : ℝ)⁻¹
  let a := Real.exp (t * D.flux I G b U - logPrice G)
  change c * (∑ u, a * D.transfer F b u s 0 U) = a * (c * ∑ u, D.transfer F b u s 0 U)
  rw [← mul_sum, mul_left_comm c]


theorem step_expectation (W : C(Config (dilate k n),ℝ)) :
    expectation volume (WilsonKernelTransport.generated volume volume
      (transition n (D.layer b s)) W) F =
      expectation volume W (drawAverage fun c => D.transfer F b c s 0) := by
  let K : WilsonKernelTransport.Kernel (X := Config (dilate k n)) (volume : Measure (Config n)) :=
    transition n (D.layer b s)
  let J := WilsonKernelTransport.joint volume K W
  let A := J * lift (I := Config (dilate k n)) F
  unfold expectation
  rw [WilsonKernelTransport.partition_generated volume volume K W]
  congr 1
  change (∫ V, (marginal volume J * F) V) = _
  rw [← marginal_mul_lift,integral_marginal,integral_prod_symm _
    (integrable_continuous_fun _ A.continuous)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [D.average_integral]
  change (∫ V, W U * K.density (V,U) * F V) = W U * ∫ V, K.density (V,U) * F V
  simp_rw [mul_assoc,integral_const_mul]

theorem chain_expectation (β : ℝ) (test : ℕ → Bool) (r : List ℝ) :
    expectation volume (Evolution.density β n (D.layers test r)) F =
      expectation volume (wilson (unit (periods n (schedule k r))) β)
        (D.chain test 0 n r F) := by
  induction r generalizing n with
  | nil => rfl
  | cons s r ih =>
    rw [layers,Evolution.density,chain]
    exact (D.step_expectation F (test r.length) s (Evolution.density β (dilate k n) (D.layers test r))).trans
      (ih _)

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
