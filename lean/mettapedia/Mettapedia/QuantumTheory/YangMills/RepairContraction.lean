import Mettapedia.QuantumTheory.YangMills.CenteredTileLinear
import Mettapedia.QuantumTheory.YangMills.RepairBand

/-!
# Strict contraction of a curvature cost on arbitrary windows

The sum of plaquette chords controls the small field part. Add a fixed
multiple of the local cover budget so its cubic saving also pays for
the nonlinear tile error and the possible changes to the prediction.
All charges are evaluated on the original fields of the history.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]

def cubicLoss := (1+D.editFactor) * (1+chordError k ^ 2)
def weight := D.cubicLoss / D.localRate
def distortion := 1 + 2 * D.weight
def chordRatio := 1 - 1 / (2 * D.distortion)
def drawCost := 16 + 2 * D.weight * noisePrice k

def chordCost (V : Field (Box n) SU2) (G : Finset (Box n)) :=
  faces V G 1 + D.weight * budget k D.q V G

theorem weight_pos : 0 < D.weight := by
  have := D.editFactor_pos
  have := D.localRate_pos
  unfold weight cubicLoss
  positivity

theorem distortion_ge : 1 ≤ D.distortion :=
  le_add_of_nonneg_right (by have := D.weight_pos; positivity)

theorem chordRatio_bounds : 0 ≤ D.chordRatio ∧ D.chordRatio < 1 := by
  have h := D.distortion_ge
  have hp : 0 < 2 * D.distortion := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

theorem drawCost_pos : 0 < D.drawCost := by
  have := D.weight_pos
  have := price_pos k
  unfold drawCost
  positivity

theorem charge_bounds (V : Field (Box n) SU2) (G : Finset (Box n)) :
    faces V G 1 ≤ D.chordCost V G ∧ D.chordCost V G ≤ D.distortion * faces V G 1 := by
  have hb : 0 ≤ budget k D.q V G :=
    (mul_nonneg (ratio_pos D.base_pos).le (faces_nn _ _ _)).trans (budget_lower D.q V G D.base_le k)
  have he : faces V G 2 ≤ 2 * faces V G 1 := by
    simp only [faces,mul_sum,pow_one]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
      by nlinarith only [front_nn V x i j, front_le V x i j]
  refine ⟨le_add_of_nonneg_right (mul_nonneg D.weight_pos.le hb),?_⟩
  rw [distortion,chordCost,add_mul,one_mul,mul_comm 2 D.weight,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((budget_upper D.q V G k).trans he) D.weight_pos.le)

omit [∀ i, NeZero (n i)] in
theorem noise_square_le (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (G : Finset (Box n)) :
    patchNoise k n U V G ≤ 2 * chordNoise k n U V G := by
  simp only [patchNoise,chordNoise,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  let B := SU2CenteredBlock.rectangle k n
  let M := B.center U (x,i)
  have h : ‖M‖ ≤ 1 := norm_mean_le _ _ _ _ _
  have hn : noise B U V x i ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    change SU2WilsonForwardNoise.square M (V (x,i)) ≤ (2:ℝ)^2
    rw [SU2WilsonForwardNoise.square]
    linarith only [h,(abs_le.mp (SU2WilsonAveragedKernel.abs_pairing_le (V (x,i)) M)).1]
  rw [sq]
  exact mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)

variable (G : Finset (Box n)) (hn : ∀ i, 2*D.m < dilate k n i)
    (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0)

include hp in
theorem chord_comparison :
    faces V G 1 ≤ faces U (D.incoming G true) 1 / 2 +
      D.cubicLoss * faces U (D.incoming G true) 3 +
      16 * chordNoise k n (D.replaced choice A U) V G := by
  let W := D.replaced choice A U
  let P := D.incoming G true
  have he : faces W (parents k G) 1 ≤ faces U P 1 + D.editFactor * faces U P 3 :=
    D.edit_cost G choice A U hp (fun x => x^1) (fun x hx hu =>
      by rw [pow_one]; exact ⟨hx,by linarith⟩)
  have hc := (D.edits G choice A U hp (le_refl 0)).2
  have hu := chord_cubic W V (parents k G) G D.odd (parents_include _ _)
  have hf := faces_nn U P 3
  have he' := mul_nonneg D.editFactor_pos.le hf
  unfold cubicLoss
  dsimp only [W,P] at *
  linarith only [he,hu,hf,he',mul_le_mul_of_nonneg_left hc (sq_nonneg (chordError k))]

private theorem ratio_loss {a b : ℝ} (h : a ≤ D.distortion*b) :
    a - b/2 ≤ D.chordRatio*a := by
  have hd : 0 < D.distortion := lt_of_lt_of_le zero_lt_one D.distortion_ge
  have he : 1 / (2 * D.distortion) * a ≤ b / 2 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [chordRatio,sub_mul,one_mul]
  exact sub_le_sub_left he _

include hn hp in
/-- Uniform in the size of the test set. At a fixed branch we pay
the sum of discrepancies of its own modified predictions. -/
theorem chord_contraction :
    D.chordCost V G ≤ D.chordRatio * D.chordCost U (D.incoming G true) +
      D.drawCost * chordNoise k n (D.replaced choice A U) V G := by
  let W := D.replaced choice A U
  let P := D.incoming G true
  have h := D.repair_flux P G hn choice A U V hp
  rw [flux,ite_eq_left rfl,show D.incoming G true \ P = ∅ by simp [P],
    show faces U ∅ 2 = 0 by simp [faces],sub_zero] at h
  have hq : budget k D.q V G + D.localRate * faces U P 3 ≤
      budget k D.q U P + noisePrice k * (2 * chordNoise k n W V G) :=
    (add_le_add le_rfl (D.recovered_ge P G U)).trans (h.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (noise_square_le W V G) (price_pos k).le)))
  have ht := mul_le_mul_of_nonneg_left hq D.weight_pos.le
  rw [mul_add,← mul_assoc D.weight D.localRate,
    show D.weight * D.localRate = D.cubicLoss from div_mul_cancel₀ _ D.localRate_pos.ne'] at ht
  have hs := D.ratio_loss (D.charge_bounds U P).2
  have hc := D.chord_comparison G choice A U V hp
  dsimp only [P,W,chordCost,drawCost] at *
  linarith only [hc,ht,hs]

open CenteredTileBound.Excess (Layer)

def layerChord (x : Layer) :=
  let := x.positive
  D.chordCost x.U x.sites

/-- Only links used to predict the requested region contribute.
A step includes the test even when no center is replaced. -/
inductive ChordMove : Layer → Layer → ℝ → Prop where
  | apply {a : Axis → ℕ} (ha : ∀ i, NeZero (a i)) (hb : ∀ i, NeZero (dilate k a i))
      (hs : ∀ i, 2*D.m < dilate k a i)
      (choice : Test.Draw (dilate k a)) (A : Box (dilate k a) → Bool)
      (U : Field (Box (dilate k a)) SU2) (V : Field (Box a) SU2)
      (H : Finset (Box a)) (hp : D.T.prob U A ≠ 0) :
      ChordMove ⟨_,hb,U,D.incoming H true⟩ ⟨_,ha,V,H⟩
        (chordNoise k a (D.replaced choice A U) V H)

theorem ChordMove.bound {D : Scheme k} {x y : Layer} {u : ℝ} (h : D.ChordMove x y u) :
    0 ≤ u ∧ D.layerChord y ≤ D.chordRatio * D.layerChord x + D.drawCost * u := by
  cases h with
  | apply ha hb hs choice A U V H hp =>
    let := ha
    let := hb
    exact ⟨chordNoise_nn _ _ _,D.chord_contraction H hs choice A U V hp⟩

variable {X : ℕ → Layer} {N : ℕ → ℝ} {m : ℕ}

/-- An arbitrary sequence of orderings and nonzero-weight branches,
with the realized errors kept separately by time. -/
theorem chord_history (h : ∀ i < m, D.ChordMove (X i) (X (i+1)) (N i)) :
    faces (X m).U (X m).sites 1 ≤ D.chordRatio ^ m * D.distortion *
      faces (X 0).U (X 0).sites 1 +
      D.drawCost * ∑ i ∈ range m, D.chordRatio ^ (m-1-i) * N i := by
  have he (i) (hi : i < m) :
      D.layerChord (X (i+1)) ≤ D.chordRatio * D.layerChord (X i) + D.drawCost * N i :=
    (h i hi).bound.2
  have hb (j) (hj : j ≤ m) :
      D.layerChord (X j) ≤ D.chordRatio ^ j * D.layerChord (X 0) +
        D.drawCost * ∑ i ∈ range j, D.chordRatio ^ (j-1-i) * N i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs : (∑ i ∈ range j, D.chordRatio ^ (j+1-1-i) * N i) =
          D.chordRatio * ∑ i ∈ range j, D.chordRatio ^ (j-1-i) * N i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [show j+1-1-i = j-1-i+1 by omega,pow_succ',mul_assoc]
      rw [sum_range_succ,hs,pow_succ]
      simp only [Nat.add_sub_cancel,tsub_self,pow_zero,one_mul]
      exact (he j hj).trans ((add_le_add (mul_le_mul_of_nonneg_left
        (ih (by omega)) D.chordRatio_bounds.1) le_rfl).trans_eq (by ring))
  have hc (x : Layer) :
      faces x.U x.sites 1 ≤ D.layerChord x ∧
        D.layerChord x ≤ D.distortion * faces x.U x.sites 1 := by
    let := x.positive
    exact D.charge_bounds _ _
  rw [mul_assoc]
  exact (hc (X m)).1.trans ((hb m le_rfl).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hc (X 0)).2 (pow_nonneg D.chordRatio_bounds.1 _)) le_rfl))

theorem eventually_chord {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ m ≥ j, ∀ (X : ℕ → Layer) (N : ℕ → ℝ),
      (∀ i < m, D.ChordMove (X i) (X (i+1)) (N i)) →
      faces (X m).U (X m).sites 1 ≤ ε * faces (X 0).U (X 0).sites 1 +
        D.drawCost * ∑ i ∈ range m, N i := by
  have hd : 0 < D.distortion := lt_of_lt_of_le zero_lt_one D.distortion_ge
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos hε hd) D.chordRatio_bounds.2
  refine ⟨j,fun m hm X N h => (D.chord_history h).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (faces_nn _ _ _))
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_) D.drawCost_pos.le))⟩
  · exact (le_div_iff₀ hd).mp ((pow_le_pow_of_le_one D.chordRatio_bounds.1
      D.chordRatio_bounds.2.le hm).trans hj.le)
  · intro i hi
    have hn' : 0 ≤ N i := (h i (mem_range.mp hi)).bound.1
    exact mul_le_of_le_one_left hn' (pow_le_one₀ D.chordRatio_bounds.1
      D.chordRatio_bounds.2.le)

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
