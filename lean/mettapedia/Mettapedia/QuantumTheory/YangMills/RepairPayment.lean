import Mettapedia.QuantumTheory.YangMills.RepairFlag

/-!
# Paying output flags in a grouped centered integration

The flag price uses the actual optimizing curvature reserve. Different
flags can share a base and distinct input windows may overlap. The
classical row lower bound before absorbing the loss at large slots is
an explicit hypothesis throughout. The number of large input sites is
controlled by the cubic dissipation, while large kernel draws use a
separate quadratic estimate.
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
open Mettapedia.Combinatorics.PolymerGas

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {A : Type*} (base : A → Box n) (V : Field (Box n) SU2)

/-- The first price is on bases, the second on individual flags. -/
def flagWeight (b d : ℝ) (G : Finset A) :=
  Real.exp (b * budget k D.q V (G.image base) + d * #G)

theorem weight_empty (b d : ℝ) : D.flagWeight base V b d ∅ = 1 := by
  simp [flagWeight,budget,D.q.reserve_empty (2*k+1) 7 (density_nn k V)]

theorem weight_ge {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (G : Finset A) :
    1 ≤ D.flagWeight base V b d G :=
  Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg hb (budget_nn _ _ _ _))
    (mul_nonneg hd (Nat.cast_nonneg _)))

theorem weight_union [DecidableEq A] {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (G H : Finset A) :
    D.flagWeight base V b d (G ∪ H) ≤
      D.flagWeight base V b d G * D.flagWeight base V b d H := by
  simp only [flagWeight,image_union,← Real.exp_add,Real.exp_le_exp]
  have hc : (#(G ∪ H) : ℝ) ≤ #G + (#H : ℝ) := by exact_mod_cast card_union_le G H
  have he := D.q.reserve_union (2*k+1) 7 (density_nn k V) (G.image base) (H.image base)
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left he hb, mul_le_mul_of_nonneg_left hc hd]

variable {D} {x y : Layer} {m : ℕ} {t w N : ℝ} {ι : Type*}
  {a b c L E δ P M J s : ℝ}

theorem FlagTransport.noise_nonneg (h : D.FlagTransport t w m x y N) : 0 ≤ N := by
  have aux {n} [∀ i, NeZero (n i)] (U : Field (Box (dilate k n)) SU2)
      (V : Field (Box n) SU2) (G : Finset (Box n)) :
      0 ≤ largeNoise k n (w*t) U V G :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      dsimp only
      split <;> positivity
  induction h with
  | start a b _ _ _ _ _ _ _ _ _ =>
    let := a
    exact aux _ _ _
  | next a b _ _ _ _ ih =>
    let := a
    exact add_nonneg ih (aux _ _ _)


/-- Prices and a strictly positive tolerance for loss per large slot
can be fixed before the coupling, the periods, and all the fields. -/
theorem payment_scales (D : Scheme k) (m : ℕ) (w : ℝ) {c₀ δ : ℝ} (hc : 0 < c₀)
    (hd : 0 < δ) :
    ∃ ζ ∈ Set.Ioc (0:ℝ) (1/128), ∃ ε : ℝ, 0 < ε ∧
      ∀ B a L : ℝ, 0 ≤ B → ζ/2 * B ≤ a → a ≤ 2*ζ*B → L ≤ ε*B →
        a * D.priceAt m w ≤ c₀*B/4 ∧ a * noisePrice k ≤ c₀*B/4 ∧
        L ≤ a * D.localRate / 2 * δ^3 ∧ L ≤ c₀*B/4 * δ^2 := by
  have hn := price_pos k
  have hr := D.localRate_pos
  have hp : 0 ≤ D.priceAt m w := le_trans (by positivity) (D.priceAt_lower m w)
  let R := noisePrice k + D.priceAt m w
  have hR : 0 < R := by unfold R; positivity
  let ζ := min (1/128) (c₀/(8*R))
  have hz : 0 < ζ := by unfold ζ; positivity
  have he : ζ*(8*R) ≤ c₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ε := min (ζ/4 * D.localRate * δ^3) (c₀/4 * δ^2)
  refine ⟨ζ,⟨hz,min_le_left _ _⟩,ε,by unfold ε; positivity,?_⟩
  intro B a L hB hlow hhigh hL
  have ha : 0 ≤ a := le_trans (by positivity) hlow
  have htotal : a * R ≤ c₀*B/4 := by
    linarith only [mul_le_mul_of_nonneg_right he hB,mul_le_mul_of_nonneg_right hhigh hR.le]
  unfold R at htotal
  refine ⟨by linarith only [htotal,mul_nonneg ha hn.le],
    by linarith only [htotal,mul_nonneg ha hp], ?_, ?_⟩
  · have hε : ε ≤ ζ/4 * D.localRate * δ^3 := min_le_left _ _
    linarith only [hL,mul_le_mul_of_nonneg_right hε hB,
      mul_le_mul_of_nonneg_right hlow (show 0 ≤ D.localRate * δ^3 by positivity)]
  · have hε : ε ≤ c₀/4 * δ^2 := min_le_right _ _
    linarith only [hL,mul_le_mul_of_nonneg_right hε hB]

theorem draw_count {Z : Type*} (S : Finset Z) (v : Z → ℝ) (hδ : 0 ≤ δ)
    {u : ℝ} (hu : u < δ) :
    δ^2 * #(S.filter fun i => δ ≤ v i) ≤
      ∑ i ∈ S, if u < v i then (v i)^2 else 0 := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans (b := ∑ i ∈ S.filter (fun i => δ ≤ v i),
    if u < v i then (v i)^2 else 0) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by split <;> positivity))
  refine sum_le_sum fun i hi => ?_
  have h := (mem_filter.mp hi).2
  rw [ite_eq_left (hu.trans_le h)]
  exact pow_le_pow_left₀ hδ h _

/-- Loss per large slot in action units. Count large input sites once,
even if several different faces at the site exceed the cutoff. The noise
sum M may include additional draws outside the necessary inverse patches. -/
theorem FlagTransport.absorb (h : D.FlagTransport t w m x y N)
    (I : Finset ι) (H : ι → Finset (Box x.n)) (hi : x.sites = I.biUnion H)
    (ha : 0 ≤ a) (hb : b ≤ a) (hc : 0 ≤ c)
    (hr : a * D.priceAt m w ≤ c/4) (hk : a * noisePrice k ≤ c/4)
    (hs : (#y.sites : ℝ) ≤ s) (hN : N ≤ M)
    (hδ : 0 ≤ δ) (hf : L ≤ a * D.localRate / 2 * δ^3)
    (hn : L ≤ c/4 * δ^2) (hj : 0 ≤ J) (hj' : δ^2 * J ≤ M)
    (hE : c * (t^2*s + P + M) - L * (#(peaks x.U x.sites δ) + J) ≤ E) :
    b * layerCost k D.q y +
        (3*c/4*t^2*s + c*P + c/2*M + a*D.localRate/2*faces x.U x.sites 3) ≤
      E + ∑ i ∈ I, a * layerCost k D.q {x with sites := H i} := by
  have hhigh : L * #(peaks x.U x.sites δ) ≤ a*D.localRate/2 * faces x.U x.sites 3 := by
    refine le_trans (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (peak_count _ _ hδ 3)
      (by have := D.localRate_pos; positivity)
  have hdraw : L * J ≤ c/4 * M := by
    refine le_trans (mul_le_mul_of_nonneg_right hn hj) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hj' (by positivity)
  have hm : a * noisePrice k * N ≤ c/4 * M :=
    (mul_le_mul_of_nonneg_right hk h.noise_nonneg).trans
      (mul_le_mul_of_nonneg_left hN (by positivity))
  have hs' : a * D.priceAt m w * t^2 * #y.sites ≤ c/4 * t^2 * s :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (sq_nonneg t))
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  linarith only [hE,hhigh,hdraw,hm,hs',h.combine I H hi ha hb]


/-- Exponentiate before integration. The retained price carries an
extra quarter of the seed exponent for each written flag. At least
half the seed exponent is left inside the integral. -/
theorem FlagTransport.weighted (h : D.FlagTransport t w m x y N)
    (I : Finset ι) (H : ι → Finset (Box x.n)) (hi : x.sites = I.biUnion H)
    (f : ι → ℝ) (π : A → Box y.n) (G : Finset A) (hy : y.sites = G.image π)
    (ha : 0 ≤ a) (hb : b ≤ a) (hc : 0 ≤ c)
    (hr : a * D.priceAt m w ≤ c/4) (hk : a * noisePrice k ≤ c/4)
    (hs : (#G : ℝ) ≤ s) (hN : N ≤ M)
    (hδ : 0 ≤ δ) (hf : L ≤ a * D.localRate / 2 * δ^3)
    (hn : L ≤ c/4 * δ^2) (hj : 0 ≤ J) (hj' : δ^2 * J ≤ M)
    (hE : c * (t^2*s + P + M) - L * (#(peaks x.U x.sites δ) + J) ≤ E) :
    let := y.positive
    D.flagWeight π y.U b (c/4*t^2) G * |Real.exp (-E) * ∏ i ∈ I, f i| ≤
      Real.exp (-(c/2*t^2*s + c*P + c/2*M + a*D.localRate/2*faces x.U x.sites 3)) *
        ∏ i ∈ I, (Real.exp (a * layerCost k D.q {x with sites := H i}) * |f i|) := by
  let := y.positive
  have hs' : (#y.sites : ℝ) ≤ s := by
    rw [hy]
    exact le_trans (by exact_mod_cast (card_image_le (s := G) (f := π))) hs
  have h0 := h.absorb I H hi ha hb hc hr hk hs' hN hδ hf hn hj hj' hE
  have h1 : layerCost k D.q y = budget k D.q y.U (G.image π) := by
    unfold layerCost
    rw [hy]
  rw [h1] at h0
  dsimp only [flagWeight]
  rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_prod,prod_mul_distrib,
    ← Real.exp_sum,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ => abs_nonneg _)
  linarith only [h0,mul_le_mul_of_nonneg_left hs (show 0 ≤ c/4*t^2 by positivity)]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
