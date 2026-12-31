import Mettapedia.QuantumTheory.YangMills.RepairRadialWindow

/-!
# Temporal radial bounds with the original input field at every step

A history specifies the input and output fields, order, nonzero
branch and measured discrepancy at each step. The only distortion
comes from converting the price to the unmodified cost at the two
endpoints, irrespective of how often the radial function changes.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box crowded)
open CoverBox.Packing (Budget)
open Mettapedia.Analysis (RadialCost)
open CenteredTileBound.Excess (Layer)

variable {k : ℕ} (D : Scheme k)

def layer (f : RadialCost) (x : Layer) :=
  let := x.positive
  price f k D.q x.U x.sites

inductive Move (f : RadialCost) : Layer → Layer → ℝ → Prop where
  | apply {a : Axis → ℕ} (ha : ∀ i, NeZero (a i)) (hb : ∀ i, NeZero (dilate k a i))
      (hs : ∀ i, 2*D.m < dilate k a i)
      (choice : Test.Draw (dilate k a)) (A : Box (dilate k a) → Bool)
      (U : Field (Box (dilate k a)) SU2) (V : Field (Box a) SU2)
      (H : Finset (Box a)) (hp : D.T.prob U A ≠ 0) :
      Move f ⟨_,hb,U,incoming D H⟩ ⟨_,ha,V,H⟩
        (Radial.paid f k a (D.replaced choice A U) V H)

structure Admissible (f g : RadialCost) (r : ℝ) : Prop where
  compare : f.Comparison g (area k) r
  low : 1/2 ≤ r
  high : r ≤ 1
  cost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x
  mass : f.val 1 ≤ (r + allowance D)*g.val 1

variable {D} {r : ℝ} {f g : RadialCost}

theorem Move.bound {x y : Layer} {u : ℝ} (h : Move D f x y u)
    (hD : D.Prepared) (hf : 0 < f.val 1) (hg : 0 < g.val 1) (T : Admissible D f g r)
    {c : ℝ → ℝ} (hc : ∀ {z}, 0 ≤ z → c z ≤ charge f g k r z) :
    layer D f y + rate D * Radial.faceSum c x.U x.sites ≤
      r * layer D g x + 2 * Radial.majorant k * u := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show Radial.faceSum c x.U x.sites ≤ Radial.faceSum (charge f g k r) x.U x.sites from
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => hc (front_nn _ _ _ _))
    (rate_pos D).le)) ?_
  cases h with
  | apply ha hb hs choice A U V H hp =>
    let := ha
    let := hb
    exact window hD hf hg T.compare T.low T.high T.cost T.mass H hs choice A U V hp

variable {m : ℕ}

private theorem geometric {w a b : ℕ → ℝ} (hr : 0 ≤ r)
    (h : ∀ i < m, w (i+1) + a i ≤ r * w i + b i) :
    w m + ∑ i ∈ range m, r^(m-1-i) * a i ≤
      r^m * w 0 + ∑ i ∈ range m, r^(m-1-i) * b i := by
  induction m with
  | zero => simp
  | succ j ih =>
    have hs (c : ℕ → ℝ) :
        (∑ i ∈ range (j+1), r^(j+1-1-i) * c i) =
          r * (∑ i ∈ range j, r^(j-1-i) * c i) + c j := by
      rw [sum_range_succ,mul_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [show j+1-1-i = j-1-i+1 by omega,pow_succ',mul_assoc]
      · simp
    rw [hs,hs,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) hr,
      h j (by omega)]

variable {X : ℕ → Layer} {N : ℕ → ℝ} {F : ℕ → RadialCost} {C : ℕ → ℝ → ℝ}

theorem history (hD : D.Prepared) (hr : 0 ≤ r) (hf : ∀ i ≤ m, 0 < (F i).val 1)
    (ht : ∀ i < m, Admissible D (F (i+1)) (F i) r)
    (hc : ∀ i < m, ∀ {z}, 0 ≤ z → C i z ≤ charge (F (i+1)) (F i) k r z)
    (h : ∀ i < m, Move D (F (i+1)) (X i) (X (i+1)) (N i)) :
    ratio D.q * Radial.faceSum (F m).val (X m).U (X m).sites +
        rate D * ∑ i ∈ range m, r^(m-1-i) * Radial.faceSum (C i) (X i).U (X i).sites ≤
      r^m * Radial.faceSum (F 0).val (X 0).U (X 0).sites +
        2 * Radial.majorant k * ∑ i ∈ range m, r^(m-1-i) * N i := by
  have he := geometric (m := m) (w := fun i => layer D (F i) (X i))
    (a := fun i => rate D * Radial.faceSum (C i) (X i).U (X i).sites)
    (b := fun i => 2 * Radial.majorant k * N i) hr
    (fun i hi => (h i hi).bound hD (hf _ hi) (hf _ hi.le) (ht i hi) (hc i hi))
  let := (X 0).positive
  let := (X m).positive
  have hu := upper (hf _ (Nat.zero_le _)) k (X 0).U (X 0).sites D.q
  have hl := lower (hf _ le_rfl) k (X m).U (X m).sites D.q D.base_le
  rw [mul_sum,mul_sum]
  refine le_trans (add_le_add hl (le_of_eq (sum_congr rfl fun i _ =>
    mul_left_comm (rate D) _ _))) (he.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hu (pow_nonneg hr _))
    (le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _))

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
