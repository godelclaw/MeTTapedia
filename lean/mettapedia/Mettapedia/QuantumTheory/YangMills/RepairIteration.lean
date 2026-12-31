import Mettapedia.QuantumTheory.YangMills.RepairMixture
import Mettapedia.QuantumTheory.YangMills.RepairDissipation

/-!
# Full cubic payment on any schedule of repaired and ordinary steps

Choose the test and the packing budget before the volume, depth or signed frames.
A repaired step pays for the cube of every input plaquette chord
and for every replacement. The bound telescopes through intervening
ordinary centered steps with the same quadratic and noise constants.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open CenteredTileBound.Excess (Layer)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing (Budget)

structure Scheme (k : ℕ) where
  T : Test
  R : ℕ
  m : ℕ
  l : ℕ
  q : Budget
  odd : 1 ≤ k
  inner : 16 ≤ T.inner
  fill : T.inner ≤ R
  collar : R + 18 ≤ m
  separate : 2*m ≤ T.outer
  crowd : T.outer + R + 20 ≤ l
  paid : 16*15^4*T.θ^2 < q.base
  small : 4*q.base ≤ (Exchange.radius k)^2
  positive : 0 < q.unit
  deep : 2*l ≤ (2*k+1)^q.h
  cut : shellCostSq m * T.ε^2 ≤ T.payment q

namespace Scheme

variable {k : ℕ}

private def prices (k l : ℕ) : Budget :=
  Budget.ofWidth ((Exchange.radius k)^2/4) ((2*l+2 : ℕ) : ℝ) (by positivity)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) l])

private theorem low_cut (m : ℕ) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    let e := min (θ/2) (Real.sqrt (a / (1 + shellCostSq m)))
    0 < e ∧ shellCostSq m * e^2 ≤ a := by
  intro e
  have hc : 0 ≤ shellCostSq m := by unfold shellCostSq; positivity
  have he : 0 < e := by unfold e; positivity
  refine ⟨he,?_⟩
  have h := pow_le_pow_left₀ he.le (min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity)] at h
  have hh := (le_div_iff₀ (by positivity : 0 < 1+shellCostSq m)).mp h
  linarith only [sq_nonneg e,hh]

/-- One explicit choice. Increasing the lift radius is allowed,
and all thresholds remain strictly positive. -/
def make (hk : 1 ≤ k) (w R m L : ℕ) (hw : 16 ≤ w) (hf : w ≤ R)
    (hm : R + 18 ≤ m) (hL : 2*m ≤ L) : Scheme k := by
  let l := L + R + 20
  let q := prices k l
  have hq : q.base = (Exchange.radius k)^2/4 := rfl
  have hu : q.unit = q.base / ((2*l+2 : ℕ) : ℝ) := rfl
  have hd : q.h = 2*l+2 := Nat.floor_natCast _
  have hr := radius_pos k
  have hq' : 0 < q.base := hq.symm ▸ (by positivity : 0 < (Exchange.radius k)^2/4)
  let θ := Exchange.radius k / 10000
  have hθ : 0 < θ := by unfold θ; positivity
  let a := ratio q * (θ/2)^2 / (4*5^4)
  have ha : 0 < a := by have := ratio_pos hq'; unfold a; positivity
  let e := min (θ/2) (Real.sqrt (a/(1+shellCostSq m)))
  have he := low_cut m hθ ha
  let T : Test := ⟨w,L,by omega,θ,e,he.1,min_le_left _ _⟩
  refine ⟨T,R,m,l,q,hk,hw,hf,hm,hL,le_rfl,?_,?_,?_,?_,he.2⟩
  · change 16*15^4*(Exchange.radius k / 10000)^2 < _
    rw [hq]
    linarith only [sq_pos_of_pos hr]
  · rw [hq]; linarith
  · rw [hu]; positivity
  · rw [hd]
    exact (show 2*l ≤ 2*l+2 by omega).trans
      ((Nat.lt_two_pow_self (n := 2*l+2)).le.trans (Nat.pow_le_pow_left (by omega) _))

variable (D : Scheme k)

theorem base_pos : 0 < D.q.base := lt_of_le_of_lt (by positivity) D.paid

theorem base_le : D.q.base ≤ 1 := by
  have hh := pow_le_pow_left₀ (radius_pos k).le (limits k).1 2
  linarith only [D.small,hh]

def coefficient := D.T.rate D.q D.l

theorem coefficient_pos : 0 < D.coefficient := D.T.rate_pos D.base_pos D.positive D.l

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

def replaced (choice : Test.Draw n) (A : Box n → Bool) :=
  LocalAxes.assemble D.m D.R (D.T.chosen (Test.priority choice) A) choice.2

def charge (choice : Test.Draw n) (A : Box n → Bool) (U : Field (Box n) SU2) :=
  faces U univ 3 + #(D.T.chosen (Test.priority choice) A)

/-- A pointwise comparison for the actual prediction and any output. -/
theorem one [∀ i, NeZero (dilate k n i)] (hn : ∀ i, 2*D.m < dilate k n i)
    (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0) :
    budget k D.q V univ + D.coefficient * D.charge choice A U ≤
      budget k D.q U univ + noisePrice k * patchNoise k n (D.replaced choice A U) V univ := by
  let W := D.replaced choice A U
  have he := D.T.local_cost (rank := Test.priority choice) (p := choice.2) (W := W)
    (I := univ) (H := univ) hp D.fill D.collar D.separate hn
    D.inner D.crowd D.paid D.base_le D.cut rfl (fun _ _ => subset_univ _)
    (Subset.refl univ) (subset_univ _) (Subset.refl (D.T.chosen (Test.priority choice) A))
    (fun _ _ _ ho _ => ho) k
  have hb := budget_step D.q D.q V univ W univ D.odd D.small
    (follows_self _) D.deep (fun _ _ => subset_univ _)
  change budget k D.q V univ + D.T.rate D.q D.l * (faces U univ 3 + #(D.T.chosen (Test.priority choice) A)) ≤
      budget k D.q U univ + noisePrice k * patchNoise k n W V univ
  linarith only [hb,he]

/-- The last two arguments are the actual squared discrepancy and
the cubic plus the number of replacements on a repaired step. -/
inductive Move : Layer → Layer → ℝ → ℝ → Prop where
  | ordinary {x y N} (h : Transition k x y N) : Move x y N 0
  | repair {a : Axis → ℕ} (ha : ∀ i, NeZero (a i)) (hb : ∀ i, NeZero (dilate k a i))
      (hn : ∀ i, 2*D.m < dilate k a i)
      (choice : Test.Draw (dilate k a)) (A : Box (dilate k a) → Bool)
      (U : Field (Box (dilate k a)) SU2) (V : Field (Box a) SU2)
      (hp : D.T.prob U A ≠ 0) :
      Move ⟨_,hb,U,univ⟩ ⟨_,ha,V,univ⟩
        (patchNoise k a (D.replaced choice A U) V univ) (D.charge choice A U)

theorem step {x y : Layer} {N c : ℝ} (h : D.Move x y N c) :
    layerCost k D.q y + D.coefficient * c ≤ layerCost k D.q x + noisePrice k * N := by
  cases h with
  | ordinary h =>
    simp only [mul_zero,add_zero]
    exact (le_add_of_nonneg_right (gain_nn k D.l D.q x)).trans
      (h.pay D.odd D.small (follows_self _) D.deep)
  | repair ha hb hn choice A U V hp =>
    let := ha
    let := hb
    exact D.one hn choice A U V hp

/-- The constants are fixed for the entire history. Every use of the
test pays the full cubic even on a branch with no replacement. -/
theorem history {X : ℕ → Layer} {N c : ℕ → ℝ} {j : ℕ}
    (h : ∀ i < j, D.Move (X i) (X (i+1)) (N i) (c i)) :
    ratio D.q * squared (X j) + D.coefficient * ∑ i ∈ range j, c i ≤
      squared (X 0) + noisePrice k * ∑ i ∈ range j, N i := by
  have he : layerCost k D.q (X j) + D.coefficient * ∑ i ∈ range j, c i ≤
      layerCost k D.q (X 0) + noisePrice k * ∑ i ∈ range j, N i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := D.step (h j (by omega))
      have hi := ih fun i hi => h i (by omega)
      rw [sum_range_succ,sum_range_succ]
      linarith only [hh,hi]
  let := (X 0).positive
  let := (X j).positive
  exact le_trans (add_le_add (budget_lower D.q _ _ D.base_le k) le_rfl)
    (he.trans (add_le_add (budget_upper _ _ _ _) le_rfl))

end Scheme

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
