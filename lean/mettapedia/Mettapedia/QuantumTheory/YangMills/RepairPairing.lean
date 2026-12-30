import Mettapedia.QuantumTheory.YangMills.RepairRows
import Mettapedia.QuantumTheory.YangMills.CenteredTileSource

/-!
# The outgoing direct row at linear high cost

Use the imaginary part of the actual plaquette product. Its vanishing
at the other central element precludes a positive lower bound there.
The quadratic error can nevertheless be paid on the entire requested
window by using the unweighted flag comparison a second time.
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
open SU2WilsonCoordinates (vector norm_vector_sq)

variable {n : Axis → ℕ} {c α t r : ℝ} (V : Field (Box n) SU2)

theorem imag_face (z : Box n) (i j : Axis) :
    ‖vector (face (unit n) V z (i,false) (j,false))‖^2 =
      (front V z i j)^2 * (1-(front V z i j)^2/4) := by
  rw [norm_vector_sq,face_square,SU2WilsonBlockIntegration.Thermal.potential_eq]
  ring

/-- On a high output, the linear price is subtracted from the
pairing with the clipped test minus half the test square. -/
def highRow (c α r : ℝ) (z : Box n) (i j : Axis) :=
  let v := front V z i j
  c * (r/v - (r/v)^2/2) * ‖vector (face (unit n) V z (i,false) (j,false))‖^2 - α*r*v

theorem highRow_bound {z : Box n} {i j : Axis} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hv : r < front V z i j) :
    (c/2-α)*r*front V z i j ≤ highRow V c α r z i j + c/4*r*(front V z i j)^2 := by
  let v := front V z i j
  have hp : 0 < v := lt_of_le_of_lt hr hv
  have hu : v ≤ 2 := front_le V z i j
  have hq : 0 ≤ 1 - v^2/4 := by nlinarith
  have he : highRow V c α r z i j = c*(r*v-r^2/2)*(1-v^2/4) - α*r*v := by
    unfold highRow
    rw [imag_face]
    change c*(r/v-(r/v)^2/2)*(v^2*(1-v^2/4))-α*r*v = _
    field_simp
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg hc hr) (sub_nonneg.mpr hv.le)) hq
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hc hr) (sq_nonneg v)) (sub_nonneg.mpr hu)
  rw [he]
  change (c/2-α)*r*v ≤ c*(r*v-r^2/2)*(1-v^2/4)-α*r*v + c/4*r*v^2
  change 0 ≤ c*r*(v-r)*(1-v^2/4) at h1
  linarith only [h1,h2]

variable (J : Axis → Axis → Finset (Box n))

theorem highRows_bound (hc : 0 ≤ c) (hr : 0 ≤ r) {G : Finset (Box n)}
    (hg : ∀ i j, J i j ⊆ G) (hv : ∀ i j, ∀ z ∈ J i j, r < front V z i j) :
    (c/2-α)*r*(∑ i, ∑ j, ∑ z ∈ J i j, front V z i j) ≤
      (∑ i, ∑ j, ∑ z ∈ J i j, highRow V c α r z i j) + c/4*r*faces V G 2 := by
  simp only [faces,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := sum_le_sum (s := J i j) fun z hz => highRow_bound V (α := α) hc hr (hv i j z hz)
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (hg i j)
    (fun z _ _ => by positivity)))

variable {k m : ℕ} {D : Scheme k} {x y : Layer} {w ν M s : ℝ}

/-- The output cost can be tested again without changing the branch
or subtracting anything from its input price. -/
theorem FlagTransport.output_square (h : D.FlagTransport t w m x y ν)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hν : ν ≤ M) (hs : (#y.sites : ℝ) ≤ s) :
    ratio D.q * (t * faces y.U y.sites 2) ≤ Real.sqrt t *
      ((t*faces x.U x.sites 1 + faces x.U x.sites 3)/2 +
        noisePrice k*M + D.priceAt m w * t^2*s) := by
  let := x.positive
  let := y.positive
  have hn := price_pos k
  have hm := h.noise_nonneg.trans hν
  have h0 := le_trans (Nat.cast_nonneg _) hs
  have hp : 0 ≤ D.priceAt m w := le_trans (by positivity) (D.priceAt_lower m w)
  have he : ratio D.q * faces y.U y.sites 2 ≤
      faces x.U x.sites 2 + (noisePrice k*M + D.priceAt m w * t^2*s) := by
    refine (budget_lower D.q y.U _ D.base_le k).trans ?_
    have hf := mul_nonneg D.localRate_pos.le (faces_nn x.U x.sites 3)
    have hh := h.pay
    simp only [layerCost] at hh
    linarith only [hf,hh,budget_upper D.q x.U x.sites k,
      mul_le_mul_of_nonneg_left hν hn.le,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ D.priceAt m w * t^2 by positivity)]
  have hw : t ≤ Real.sqrt t := (Real.le_sqrt ht ht).mpr (by nlinarith)
  have hc := cubic_interpolation ht x.U x.sites
  linarith only [hc,mul_le_mul_of_nonneg_left he ht,
    mul_le_mul_of_nonneg_right hw (show 0 ≤ noisePrice k*M + D.priceAt m w * t^2*s
      by positivity)]

/-- The selected list can contain any subset of the high output
faces, including the two possible orders at a common base. -/
theorem FlagTransport.highRows (h : D.FlagTransport t w m x y ν)
    (L : Axis → Axis → Finset (Box y.n)) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 2*t) (hν : ν ≤ M) (hs : (#y.sites : ℝ) ≤ s)
    (hg : ∀ i j, L i j ⊆ y.sites) (hv : ∀ i j, ∀ z ∈ L i j, r < front y.U z i j) :
    (c/2-α)*r*(∑ i, ∑ j, ∑ z ∈ L i j, front y.U z i j) ≤
      (∑ i, ∑ j, ∑ z ∈ L i j, highRow y.U c α r z i j) +
      c/(2*ratio D.q) * Real.sqrt t *
        ((t*faces x.U x.sites 1 + faces x.U x.sites 3)/2 +
          noisePrice k*M + D.priceAt m w * t^2*s) := by
  refine (highRows_bound y.U L hc hr hg hv).trans (add_le_add le_rfl ?_)
  have hp := ratio_pos D.base_pos
  conv_rhs => rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity)]
  have hf := faces_nn y.U y.sites 2
  linarith only [mul_le_mul_of_nonneg_left (h.output_square ht ht' hν hs) hc,
    mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ c * ratio D.q * faces y.U y.sites 2 by positivity)]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
