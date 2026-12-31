import Mettapedia.QuantumTheory.YangMills.RepairFlux

/-!
# Paying for high plaquettes without passing a cover to the next scale

The input window only needs to contain the high bases among the
suppliers of the output. Any other input included in the window also
earns the cubic saving. Only the large discrepancies of the actual
draws are charged individually. The remaining price is quadratic in
the cutoff times the number of requested output bases.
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
open CoverBox (box)

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]

def parentCount (k : ℕ) := (2 * patchRadius k + 1)^4

def supplierCount :=
  (parentCount k * (2*(D.R+4)+1)^4 * 29^4 * (2*(D.l+7)+1)^4 +
    parentCount k) * (2*(D.R+4)+1)^4

omit [∀ i, NeZero (n i)] in
theorem parents_card (k : ℕ) (G : Finset (Box n)) :
    #(parents k G) ≤ #G * parentCount k :=
  card_biUnion_le_card_mul G _ _ (fun _ _ => CoverBox.card _ _)

omit [∀ i, NeZero (n i)] in
theorem suppliers_card (G : Finset (Box n)) :
    #(D.incoming G true) ≤ #G * D.supplierCount := by
  let c := (2*(D.R+4)+1)^4
  let d := (2*(D.l+7)+1)^4
  have ha : #(D.guard ∅ G) ≤ #G * parentCount k * c := by
    simp [guard,buffer]
    exact (covered_card _ _).trans (Nat.mul_le_mul_right _ (parents_card _ _))
  have hb : #(D.near G) ≤ #G * parentCount k * c * 29^4 :=
    (covered_card _ _).trans (Nat.mul_le_mul_right _ ha)
  have hc : #(D.buffer (D.near G) G) ≤ #G * parentCount k * c * 29^4 * d +
      #G * parentCount k :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((covered_card _ _).trans (Nat.mul_le_mul_right _ hb)) (parents_card k G))
  exact ((covered_card _ _).trans (Nat.mul_le_mul_right c hc)).trans (by
    change _ ≤ #G * ((parentCount k * c * 29^4 * d + parentCount k) * c)
    exact le_of_eq (by ring))

omit [∀ i, NeZero (n i)] in
theorem rim_card (G : Finset (Box n)) : #(Excess.rim G) ≤ 5 * #G := by
  refine (card_union_le _ _).trans ?_
  have h := card_biUnion_le_card_mul (univ : Finset Axis)
    (fun i => G.image fun x => x+unit n i) (#G) (fun _ _ => card_image_le)
  refine (Nat.add_le_add_left h _).trans ?_
  simp [Axis]
  omega

def largeNoise (k : ℕ) (n : Axis → ℕ) (w : ℝ)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (G : Finset (Box n)) :=
  ∑ i, ∑ x ∈ Excess.rim G,
    let a := noise (SU2CenteredBlock.rectangle k n) U V x i
    if w < a then a^2 else 0

omit [∀ i, NeZero (n i)] in
theorem small_noise_cost (k : ℕ) (w : ℝ)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (G : Finset (Box n)) :
    patchNoise k n U V G ≤ largeNoise k n w U V G + 20*w^2*#G := by
  have h : patchNoise k n U V G ≤
      largeNoise k n w U V G + ∑ _i : Axis, ∑ _x ∈ Excess.rim G, w^2 := by
    rw [patchNoise,largeNoise,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    dsimp only
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rename_i h
      rw [zero_add]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt h) _
  refine h.trans (add_le_add le_rfl ?_)
  have hc : (#(Excess.rim G) : ℝ) ≤ 5 * #G := by exact_mod_cast rim_card G
  simp only [Axis, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg w)]

omit [∀ i, NeZero (n i)] in
theorem unmarked_cost (I : Finset (Box (dilate k n))) (G : Finset (Box n))
    (U : Field (Box (dilate k n)) SU2) {t : ℝ}
    (hu : ∀ x ∈ D.incoming G true \ I, ∀ i j, front U x i j ≤ t) :
    faces U (D.incoming G true \ I) 2 ≤ 16 * D.supplierCount * t^2 * #G := by
  let L := D.incoming G true \ I
  have hc : (#L : ℝ) ≤ (#G : ℝ) * D.supplierCount := by
    exact_mod_cast (card_le_card (sdiff_subset : L ⊆ _)).trans (D.suppliers_card G)
  refine le_trans (b := ∑ _i : Axis, ∑ _j : Axis, ∑ _x ∈ L, t^2)
    (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x hx =>
      pow_le_pow_left₀ (front_nn _ _ _ _) (hu x hx i j) _) ?_
  simp only [Axis, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t)]

/-- The measured large draws are summed without multiplying by the
number of times their links occur in the face stencils. The threshold
is w times the fine cutoff t. -/
inductive FlagTransport (t w : ℝ) : ℕ → Layer → Layer → ℝ → Prop where
  | start {n : Axis → ℕ} (a : ∀ i, NeZero (n i)) (b : ∀ i, NeZero (dilate k n i))
      (I : Finset (Box (dilate k n))) (G : Finset (Box n))
      (hn : ∀ i, 2*D.m < dilate k n i)
      (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
      (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
      (hp : D.T.prob U A ≠ 0)
      (hu : ∀ x ∈ D.incoming G true \ I, ∀ i j, front U x i j ≤ t) :
      FlagTransport t w 0 ⟨_,b,U,I⟩ ⟨_,a,V,G⟩
        (largeNoise k n (w*t) (D.replaced choice A U) V G)
  | next {n : Axis → ℕ} (a : ∀ i, NeZero (n i)) (b : ∀ i, NeZero (dilate k n i))
      {m : ℕ} {x : Layer} {N : ℝ}
      (G : Finset (Box n)) (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
      (prev : FlagTransport t w m x ⟨_,b,U,parents k G⟩ N) :
      FlagTransport t w (m+1) x ⟨_,a,V,G⟩ (N + largeNoise k n (w*t) U V G)

def priceAt (m : ℕ) (w : ℝ) :=
  (16 * (D.supplierCount : ℝ) + 20 * noisePrice k * w^2) *
    ((parentCount k : ℝ) + 1)^m

theorem priceAt_lower (m : ℕ) (w : ℝ) :
    20 * noisePrice k * w^2 ≤ D.priceAt m w := by
  have hh := price_pos k
  exact le_trans (le_add_of_nonneg_left (show 0 ≤ 16 * (D.supplierCount : ℝ) by positivity))
    (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))

omit [∀ i, NeZero (n i)] in
theorem more_bases (w t : ℝ) (G : Finset (Box n)) (m : ℕ) :
    D.priceAt m w * t^2 * #(parents k G) + noisePrice k * (20 * (w*t)^2 * #G) ≤
      D.priceAt (m+1) w * t^2 * #G := by
  have hc : (#(parents k G) : ℝ) ≤ (#G : ℝ) * parentCount k := by
    exact_mod_cast parents_card k G
  have hp := D.priceAt_lower m w
  have hn := price_pos k
  have hm : 0 ≤ D.priceAt m w := le_trans (by positivity) hp
  have he : D.priceAt (m+1) w = D.priceAt m w * ((parentCount k : ℝ)+1) := by
    rw [priceAt,priceAt,pow_succ _ m,← mul_assoc]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ D.priceAt m w * t^2 by positivity),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ t^2 * (#G : ℝ) by positivity)]

variable {D} {x y : Layer} {m : ℕ} {t w N : ℝ}

theorem FlagTransport.pay (h : D.FlagTransport t w m x y N) :
    layerCost k D.q y + D.localRate * faces x.U x.sites 3 ≤
      layerCost k D.q x + noisePrice k * N + D.priceAt m w * t^2 * #y.sites := by
  induction h with
  | start a b I G hn choice A U V hp hu =>
    let := a
    let := b
    have hh := D.repair_flux I G hn choice A U V hp
    have ha := D.recovered_ge I G U
    have hb := D.unmarked_cost I G U hu
    have hc := small_noise_cost k (w*t) (D.replaced choice A U) V G
    simp only [flux,ite_true] at hh
    simp only [layerCost,priceAt,pow_zero,mul_one]
    linarith only [ha,hb,hh,mul_le_mul_of_nonneg_left hc (price_pos k).le]
  | @next n a b m x N G U V _ ih =>
    let := a
    let := b
    have hh := D.ordinary_flux (parents k G) G U V
    simp [flux,incoming,faces] at hh
    have hc := small_noise_cost k (w*t) U V G
    simp only [layerCost] at ih ⊢
    linarith only [hh,ih,mul_le_mul_of_nonneg_left hc (price_pos k).le,
      D.more_bases w t G m]

/-- Each incoming label can use a separate optimized cover. The
inequality needs neither separation of the label windows nor a
choice of compatible minimizers. -/
theorem FlagTransport.combine {ι : Type*} (h : D.FlagTransport t w m x y N)
    (I : Finset ι) (H : ι → Finset (Box x.n)) (hc : x.sites = I.biUnion H)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ a) :
    b * layerCost k D.q y + a * D.localRate * faces x.U x.sites 3 ≤
      (∑ i ∈ I, a * layerCost k D.q {x with sites := H i}) +
        a * (noisePrice k * N + D.priceAt m w * t^2 * #y.sites) := by
  let := x.positive
  let := y.positive
  have he : layerCost k D.q x ≤ ∑ i ∈ I, layerCost k D.q {x with sites := H i} := by
    unfold layerCost
    rw [hc]
    exact D.q.reserve_sum (2*k+1) 7 (density_nn k x.U) H I
  have hn : 0 ≤ layerCost k D.q y := budget_nn _ _ _ _
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h.pay ha, mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_right hb hn]

/-- Pull an exponential weight on the retained field inside the
product of the signed input terms. A loss from unmarked inputs and
small noise is paid per requested output base. -/
theorem FlagTransport.packet {ι : Type*} (h : D.FlagTransport t w m x y N)
    (I : Finset ι) (H : ι → Finset (Box x.n)) (hc : x.sites = I.biUnion H)
    (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ a) :
    Real.exp (b * layerCost k D.q y + a * D.localRate * faces x.U x.sites 3 -
        a * (noisePrice k * N + D.priceAt m w * t^2 * #y.sites)) * |∏ i ∈ I, f i| ≤
      ∏ i ∈ I, (Real.exp (a * layerCost k D.q {x with sites := H i}) * |f i|) := by
  rw [prod_mul_distrib,← Real.exp_sum,abs_prod]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_iff_le_add.mpr (h.combine I H hc ha hb)))
    (prod_nonneg fun _ _ => abs_nonneg _)

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
