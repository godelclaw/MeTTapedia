import Mettapedia.QuantumTheory.YangMills.RepairActionSum

/-!
# The exceptional action estimate from local tests

Sum the rows assigned to one region, in units of the running coupling.
The comparison uses a single punctured prediction and any finite
number of subsequent centered steps. The hypotheses on the remaining
mismatch and Gram rows are pointwise stencil bounds and incidence
bounds. The estimate retains an explicit cubic dissipation term.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open CenteredTileBound.Excess (Layer)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Analysis.RadialCost (huber)

variable {c t r α a η d s : ℝ} {n : Axis → ℕ} (U : Field (Box n) SU2)

/-- The low outgoing contact needs no square budget from a flag.
The number of assigned rows is charged to the seeds. -/
theorem low_budget (P : Axis → Axis → Finset (Box n)) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 2*t)
    (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hl : ∀ i j, ∀ x ∈ P i j, front U x i j ≤ r) (hp : count P ≤ d*s) :
    -(2*c*d*Real.sqrt t * (t^2*s)) ≤ lowSum U P c := by
  apply le_trans _ (low_total U P hc hl)
  apply neg_le_neg
  have hh : t^2 ≤ Real.sqrt t :=
    le_trans (by nlinarith : t^2 ≤ t) ((Real.le_sqrt ht ht).mpr (by nlinarith))
  calc
    _ ≤ d*s * (c*(2*t)^4/8) := mul_le_mul hp
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr hr' 4) hc) (by norm_num)) (by positivity) (by positivity)
    _ = 2*c*d*(t^2) * (t^2*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by positivity)) (by positivity)

variable {Z R ι : Type*} [DecidableEq Z] {k m : ℕ} {D : Scheme k}
  {x y : Layer} {w ν p p' K c' α' : ℝ}

def allowance (D : Scheme k) (m : ℕ) (w c' K d t : ℝ) :=
  (lossFactor D m w c' + K*d + 2*c'*d)*Real.sqrt t

def auxSum {T : Type*} (A : Finset T) (L : ℝ) (u f : T → Color) :=
  ∑ i ∈ A, (huber L ‖u i‖/2 - ⟪f i,u i⟫ + ‖f i‖^2/2)

theorem auxSum_nn {T : Type*} (A : Finset T) {L : ℝ} (hL : 0 ≤ L)
    (u f : T → Color) (hf : ∀ i ∈ A, ‖f i‖ ≤ L) : 0 ≤ auxSum A L u f :=
  sum_nonneg fun i hi => (auxiliary hL _ _ (hf i hi)).1

/-- The parameter a pays each seed, input chord and large draw.
The coefficients p and p' charge the incoming and outgoing windows.
Nonnegative squares and capped auxiliary
input rows are omitted. Subtract the signed error on the right. -/
theorem estimate (h : D.FlagTransport t w m x y ν)
    (I : Finset ι) (H : ι → Finset (Box x.n)) (hi : x.sites = I.biUnion H)
    (hp : 0 ≤ p) (hp' : p' ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : t ≤ r) (hr' : r ≤ 2*t)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hη : 0 ≤ η) (ha : 0 ≤ a)
    (ha₀ : a ≤ c*η^2/4) (ha₁ : a ≤ α/64) (ha₂ : a ≤ 1/4) (ha₃ : a ≤ c'/2 - α')
    (hprice : p * D.priceAt m w ≤ a/4) (hnoise : p * noisePrice k ≤ a/4)
    (X : Axis → Axis → Finset (Box x.n)) (f : Axis → Axis → Box x.n → Color)
    (hw : ∀ z ∈ x.sites, ∃ i j, t < front x.U z i j)
    (hx : ∀ z ∈ x.sites, ∀ i j, i < j → t < front x.U z i j → z ∈ X i j)
    (hf : ∀ i j, ∀ z ∈ X i j, Real.sqrt c * ‖f i j z‖ ≤ min (c*η*t/4) (α*t/2))
    (q : Z → ℍ) (v : Z → SU2) (z : Z → Color) (A Y : Finset Z) (hy : Y ⊆ A)
    (hq : ∀ i ∈ A, ‖q i‖ ≤ 1)
    (hz : ∀ i ∈ Y, max t ‖z i‖ ≤ draw (q i) (v i)) (hν : ν ≤ mass q v Y)
    (L P : Axis → Axis → Finset (Box y.n)) (hg : ∀ i j, L i j ⊆ y.sites)
    (hg' : ∀ u ∈ y.sites, ∃ i j, u ∈ L i j)
    (hv : ∀ i j, ∀ u ∈ L i j, r < front y.U u i j)
    (hl : ∀ i j, ∀ u ∈ P i j, front y.U u i j ≤ r)
    (hs : count L ≤ s)
    (hs' : s ≤ count (seeded x.U X η t) + #Y + count L)
    (J : Finset R) (F : R → Finset (Box x.n)) (N : R → Finset Z) (err : R → ℝ)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hP : count P ≤ d*s) (hJ : (#J : ℝ) ≤ d*s)
    (hF : ∀ i ∈ J, F i ⊆ x.sites) (hN : ∀ i ∈ J, N i ⊆ Y)
    (hS : ∀ u ∈ x.sites, (#(J.filter fun i => u ∈ F i) : ℝ) ≤ d)
    (hY : ∀ u ∈ Y, (#(J.filter fun i => u ∈ N i) : ℝ) ≤ d)
    (hR : ∀ i ∈ J, err i ≤ K * (t^3 + t * (faces x.U (F i) 2 +
                                      ∑ u ∈ N i, draw (q u) (v u)^2)))
    (he : allowance D m w c' K d t ≤ min (a/4) (p*D.localRate/2)) :
    p' * layerCost k D.q y +
        (a/2*(t^2*s + t*faces x.U x.sites 1 + mass q v Y) +
          p*D.localRate/2*faces x.U x.sites 3) ≤
      (inputSum x.U X c α t f + (∑ i ∈ A, noiseRow (q i) (v i) (z i)) +
        highSum y.U L c' α' r + lowSum y.U P c' - ∑ i ∈ J, err i) +
        ∑ i ∈ I, p * layerCost k D.q {x with sites := H i} := by
  have h0 := (base_count L y.sites hg').trans hs
  have hs₀ := (Nat.cast_nonneg _).trans h0
  let M := mass q v Y
  let Q := t^2*s + t*faces x.U x.sites 1 + M + faces x.U x.sites 3
  have hi₀ := input_total x.U X hc ht hη ha ha₀ ha₁ x.sites hw hx f hf
  have hi₁ := noise_total q v ht ha ha₂ hy z hq hz
  have hi₂ := output_total h L hc' ha ha₃ ht ht' hr hr' hν h0 hg hv
  have hi₃ := low_budget y.U P hc' ht ht' (ht.trans hr) hr' hd hs₀ hl hP
  have hin := row_estimate ht ht' hK hd hs₀ x.U x.sites J F Y N
    (fun u => draw (q u) (v u)) err hJ hF hN hS hY
    (show (∑ u ∈ Y, draw (q u) (v u)^2) ≤ M from le_rfl) hR
  apply h.rows I H hi hp hp' ha ht hprice hnoise h0 hν
    (le_min_iff.mp he).1 (le_min_iff.mp he).2 le_rfl
  have hm : 0 ≤ M := h.noise_nonneg.trans hν
  have hh : t^2*s ≤ Q := by
    unfold Q
    linarith only [hm,mul_nonneg ht (faces_nn x.U x.sites 1),faces_nn x.U x.sites 3]
  have hl' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*c'*d*Real.sqrt t by positivity)
  unfold allowance
  dsimp only [Q,M] at hin hl'
  linarith only [hi₀,hi₁,hi₂,hi₃,hin,hl',mul_le_mul_of_nonneg_left hs'
    (show 0 ≤ a*t^2 by positivity)]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
