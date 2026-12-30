import Mettapedia.QuantumTheory.YangMills.RepairPayment

/-!
# Interpolation for row errors with overlapping reads

In action units the price t times the linear chord and the cubic
saving from a repair absorb a quadratic mismatch with factor √t.
Sum this estimate on the actual field, with arbitrary incidence
between assigned rows and their supplier sites. There is no lower
cutoff on the size of a chord and no bound on the number of rows
except in terms of the number of seeds.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open CenteredTileBound.Excess (Layer)
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} {u t d : ℝ} {R Z : Type*}

theorem chord_error (ht : 0 ≤ t) (hu : 0 ≤ u) :
    t*u^2 ≤ Real.sqrt t/2 * (t*u + u^3) := by
  have he := mul_nonneg (mul_nonneg (Real.sqrt_nonneg t) hu)
    (sq_nonneg (Real.sqrt t - u))
  have hs := Real.sq_sqrt ht
  linarith only [he,congrArg (fun z => z*u^2) hs,congrArg (fun z => z*Real.sqrt t*u) hs]

theorem cubic_interpolation (ht : 0 ≤ t) (U : Field (Box n) SU2) (S : Finset (Box n)) :
    t * faces U S 2 ≤ Real.sqrt t/2 * (t * faces U S 1 + faces U S 3) := by
  simp only [faces,pow_one,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    chord_error ht (front_nn _ _ _ _)

theorem overlap_sum [DecidableEq Z] (A : Finset R) (S : Finset Z) (H : R → Finset Z)
    (hH : ∀ r ∈ A, H r ⊆ S) (hd : ∀ z ∈ S, (#(A.filter fun r => z ∈ H r) : ℝ) ≤ d)
    (p : Z → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z) :
    (∑ r ∈ A, ∑ z ∈ H r, p z) ≤ d * ∑ z ∈ S, p z := by
  have he (r) (hr : r ∈ A) :
      ∑ z ∈ H r, p z = ∑ z ∈ S, if z ∈ H r then p z else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hH r hr)]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hd z hz) (hp z hz)

theorem faces_overlap (A : Finset R) (S : Finset (Box n)) (H : R → Finset (Box n))
    (hH : ∀ r ∈ A, H r ⊆ S) (hd : ∀ z ∈ S, (#(A.filter fun r => z ∈ H r) : ℝ) ≤ d)
    (U : Field (Box n) SU2) (j : ℕ) :
    (∑ r ∈ A, faces U (H r) j) ≤ d * faces U S j := by
  unfold faces
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun a _ => overlap_sum A S H hH hd (fun z => front U z i a ^ j)
    (fun z _ => pow_nonneg (front_nn _ _ _ _) _)


variable [DecidableEq Z] {K s : ℝ} {M : ℝ}

/-- The analytic input is a bound on each row by the squares in
its two stencils plus a small constant. Neither stencil has to be
disjoint from that of any other row. -/
theorem row_estimate (ht : 0 ≤ t) (ht' : t ≤ 1) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (U : Field (Box n) SU2) (S : Finset (Box n))
    (A : Finset R) (H : R → Finset (Box n)) (Y : Finset Z) (N : R → Finset Z)
    (v : Z → ℝ) (err : R → ℝ)
    (hA : (#A : ℝ) ≤ d * s)
    (hH : ∀ r ∈ A, H r ⊆ S) (hN : ∀ r ∈ A, N r ⊆ Y)
    (hS : ∀ z ∈ S, (#(A.filter fun r => z ∈ H r) : ℝ) ≤ d)
    (hY : ∀ z ∈ Y, (#(A.filter fun r => z ∈ N r) : ℝ) ≤ d)
    (hM : ∑ z ∈ Y, (v z)^2 ≤ M)
    (hE : ∀ r ∈ A, err r ≤ K * (t^3 + t * (faces U (H r) 2 + ∑ z ∈ N r, (v z)^2))) :
    ∑ r ∈ A, err r ≤ K*d*Real.sqrt t * (t^2*s + t*faces U S 1 + M + faces U S 3) := by
  have htS : t ≤ Real.sqrt t := (Real.le_sqrt ht ht).mpr (by nlinarith)
  have hc : t * faces U S 2 ≤ Real.sqrt t * (t * faces U S 1 + faces U S 3) :=
    (cubic_interpolation ht U S).trans (mul_le_mul_of_nonneg_right
      (by linarith only [Real.sqrt_nonneg t]) (add_nonneg
        (mul_nonneg ht (faces_nn _ _ _)) (faces_nn _ _ _)))
  have he := faces_overlap A S H hH hS U 2
  have hh := (overlap_sum A Y N hN hY (fun z => (v z)^2)
    (fun z _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hM hd)
  have hm := le_trans (sum_nonneg fun z _ => sq_nonneg _) hM
  apply (sum_le_sum hE).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib]
  calc
    _ ≤ K * (d*s*t^3 + t * (d * faces U S 2 + d * M)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add he hh) ht)) hK
    _ = K*d*(t*(t^2*s+M) + t*faces U S 2) := by ring
    _ ≤ K*d*(Real.sqrt t*(t^2*s+M) + Real.sqrt t*(t*faces U S 1 + faces U S 3)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right htS (by positivity)) hc) (by positivity)
    _ = _ := by ring


variable {k m : ℕ} {D : Scheme k} {x y : Layer} {w ν a b c E ε err : ℝ} {ι : Type*}

/-- Absorb the whole row estimate at once. The seed cost, the linear
chord cost and the measured noise retain at least half their coefficient.
The last term retains half the cubic saving on the actual input sites. -/
theorem FlagTransport.rows (h : D.FlagTransport t w m x y ν)
    (I : Finset ι) (H : ι → Finset (Box x.n)) (hi : x.sites = I.biUnion H)
    (ha : 0 ≤ a) (hb : b ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : a * D.priceAt m w ≤ c/4) (hk : a * noisePrice k ≤ c/4)
    (hs : (#y.sites : ℝ) ≤ s) (hν : ν ≤ M)
    (he : ε ≤ c/4) (he' : ε ≤ a*D.localRate/2)
    (herr : err ≤ ε * (t^2*s + t*faces x.U x.sites 1 + M + faces x.U x.sites 3))
    (hE : c * (t^2*s + t*faces x.U x.sites 1 + M) - err ≤ E) :
    b * layerCost k D.q y +
        (c/2*(t^2*s + t*faces x.U x.sites 1 + M) + a*D.localRate/2*faces x.U x.sites 3) ≤
      E + ∑ i ∈ I, a * layerCost k D.q {x with sites := H i} := by
  have hn := h.noise_nonneg
  have hM := hn.trans hν
  have h0 := le_trans (Nat.cast_nonneg _) hs
  have hf := faces_nn x.U x.sites 1
  have hu := mul_nonneg ht hf
  have hh : a * noisePrice k * ν ≤ c/4 * M :=
    (mul_le_mul_of_nonneg_right hk hn).trans (mul_le_mul_of_nonneg_left hν (by positivity))
  have hs' : a * D.priceAt m w * t^2 * #y.sites ≤ c/4 * t^2 * s :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (sq_nonneg t))
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  linarith only [hE,herr,hs',hh,h.combine I H hi ha hb,
    mul_le_mul_of_nonneg_right he
      (show 0 ≤ t^2*s + t*faces x.U x.sites 1 + M by positivity),
    mul_le_mul_of_nonneg_right he' (faces_nn x.U x.sites 3),mul_nonneg hc hu]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
