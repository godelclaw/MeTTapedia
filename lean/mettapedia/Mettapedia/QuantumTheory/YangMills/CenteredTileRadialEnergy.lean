import Mettapedia.QuantumTheory.YangMills.CenteredTileRadialReserve

/-!
# Radial descent with unrestricted output

A large output from a small patch has a large discrepancy on an incident
edge. This pays for all orientations above the cutoff without a term
proportional to the number of sites. Below the cutoff use the extra
power estimate and retain part of the surplus of the change in scale.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Analysis (RadialCost)

variable {k : ℕ} {n : Axis → ℕ} (f : RadialCost)

theorem majorant_large (k : ℕ) : 49152 ≤ majorant k := by
  have hn : 0 ≤ overlap k := by unfold overlap; positivity
  have hs : 1 ≤ overlap k := by
    unfold overlap
    exact one_le_pow₀ (by simp)
  have hc : 1 ≤ coefficient k := by
    have hh : (1:ℝ) ≤ #(paths k) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr (paths_available k))
    exact one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ (by simp))
  have hs' : 10 ≤ overlap k := by
    have hm : 2 ≤ patchRadius k := by unfold patchRadius; omega
    have hl : (2:ℝ) ≤ patchRadius k := by exact_mod_cast hm
    have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5)
      (show 5 ≤ 2*(patchRadius k:ℝ)+1 by linarith) 4
    unfold overlap
    linarith only [hi]
  have hi : 128 ≤ singleFactor k := by
    unfold singleFactor
    have := strip_nn k
    have ho := one_le_pow₀ (show 1 ≤ 1+stripFactor k by linarith) (n := 2)
    linarith only [hc,this,one_le_mul_of_one_le_of_one_le hc ho]
  unfold majorant
  linarith only [mul_le_mul hs' hi (by norm_num) hn,hs,hi]

theorem adjust_pos (k : ℕ) : 0 < adjust k := by
  unfold adjust
  linarith only [majorant_least k]

theorem cutoff (hk : 1 ≤ k) :
    radius k ≤ 1/(2*adjust k) ∧
    area k * radius k + err k (radius k) ≤ 1/(2*adjust k)/2 := by
  have hp := area_pos k
  have hm : 0 < majorant k := by linarith only [majorant_least k]
  have ha := area_large hk
  have he : area k * radius k = 1/(2^22 * majorant k) := by
    unfold radius
    field_simp
  have hs : stripFactor k ≤ majorant k := by
    have hn : 0 ≤ overlap k := by unfold overlap; positivity
    have hi : stripFactor k ≤ singleFactor k := by
      unfold singleFactor
      linarith only [mul_nonneg (coefficient_pos k).le (sq_nonneg (1+stripFactor k)),
        coefficient_pos k,strip_nn k]
    unfold majorant
    linarith only [hn,hi,single_nn k,mul_nonneg hn (single_nn k)]
  have hw : 4 * stripFactor k * radius k ≤ 1 := by
    rw [radius,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hs,mul_le_mul_of_nonneg_right ha hm.le,hm]
  have hg : err k (radius k) ≤ radius k := by
    have hh := mul_le_mul_of_nonneg_right hw (radius_pos k).le
    unfold err
    unfold stripFactor at hh
    linarith only [hh]
  have hj : 2 * (area k * radius k) ≤ 1/(2*adjust k)/2 := by
    rw [he,adjust]
    field_simp
    norm_num
  have hi := radius_pos k
  constructor <;> linarith only [mul_le_mul_of_nonneg_right ha hi.le,hi,hj,hg]

def energy (k : ℕ) (u : ℝ) :=
  max (f.val u / 2) (f.val u - adjust k * higher f u)

theorem energy_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : energy f k u ≤ f.val u :=
  max_le (by linarith only [f.nonneg hu]) (sub_le_self _
    (mul_nonneg (adjust_pos k).le (higher_nn f hu)))

theorem energy_eq {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1/(2*adjust k)) :
    energy f k u = f.val u - adjust k * higher f u := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (adjust_pos _))] at h
  unfold energy higher
  exact max_eq_right (by linarith only [mul_le_mul_of_nonneg_right h (f.nonneg hu)])

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

theorem below (H : Finset (Box n))
    (h : ∀ x ∈ H, ∀ i j, front V x i j ≤ 1/(2*adjust k)) :
    faceSum (energy f k) V H = faceSum f.val V H - adjust k * faceSum (higher f) V H := by
  simp only [faceSum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun x hx => energy_eq f (front_nn _ _ _ _) (h x hx i j)

private def pairPrice (x : Box n) (i j : Axis) :=
  edgePrice f k n U V x i + edgePrice f k n U V (x+unit n i) j

private def totalPrice (x : Box n) :=
  ∑ i, ∑ j, (pairPrice f U V x i j + pairPrice f U V x j i)

private theorem facing (x : Box n) (i j : Axis) :
    pairPrice f U V x i j + pairPrice f U V x j i ≤ totalPrice f U V x := by
  let p (a b) := pairPrice f U V x a b + pairPrice f U V x b a
  have hn (a b) : 0 ≤ p a b :=
    add_nonneg (add_nonneg (edgePrice_nn _ _ _ _ _) (edgePrice_nn _ _ _ _ _))
      (add_nonneg (edgePrice_nn _ _ _ _ _) (edgePrice_nn _ _ _ _ _))
  exact (single_le_sum (f := p i) (fun b _ => hn i b) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, p a b)
      (fun a _ => sum_nonneg fun _ _ => hn _ _) (mem_univ i))

private theorem large {u t v R a b c d : ℝ} (hu : 0 ≤ u) (hv : t < v)
    (hs : u ≤ t ∨ u = v) (hr : R ≤ t/2) (h : v ≤ R + (a+b+(c+d)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    f.val u ≤ 64*(f.val a+f.val b+(f.val c+f.val d)) := by
  let m := max (max a b) (max c d)
  have hm : 0 ≤ m := le_trans ha ((le_max_left a b).trans (le_max_left _ _))
  have he : u ≤ 8*m := by
    have h₁ := (le_max_left a b).trans (le_max_left _ (max c d))
    have h₂ := (le_max_right a b).trans (le_max_left _ (max c d))
    have h₃ := (le_max_left c d).trans (le_max_right (max a b) _)
    have h₄ := (le_max_right c d).trans (le_max_right (max a b) _)
    unfold m
    rcases hs with hs|hs <;> linarith
  have hi := (f.mono hu he).trans (f.scale hm (by norm_num))
  have hj : f.val m ≤ f.val a+f.val b+(f.val c+f.val d) := by
    unfold m
    simp only [max_def]
    split_ifs <;> linarith only [f.nonneg ha,f.nonneg hb,f.nonneg hc,f.nonneg hd]
  linarith only [hi,hj]

private theorem large_site (hk : 1 ≤ k) {x : Box n}
    (hu : ∀ y ∈ box (patchRadius k) (anchor k n x), ∀ i j, front U y i j ≤ radius k)
    (hx : ¬ ∀ i j, front V x i j ≤ 1 / (2 * adjust k)) :
    (∑ i, ∑ j, f.val (front V x i j)) ≤ 1024*totalPrice f U V x := by
  push Not at hx
  obtain ⟨a,b,hab⟩ := hx
  let t := 1/(2*adjust k)
  have he (i j) (hlt : t < front V x i j) (u : ℝ) (hu' : 0 ≤ u) (hc : u ≤ t ∨ u = front V x i j) :
      f.val u ≤ 64*totalPrice f U V x := by
    have hh := CenteredTileBound.bound (rectangle k n) U V x i j (radius_pos k).le
      (on_box U _ _ hu)
    have ht := tiles_local k U _ (Subset.rfl : box (patchRadius k) (anchor k n x) ⊆ _) i j (radius k)
    have hz (y) : clipped U (radius k) (box (patchRadius k) (anchor k n x)) i j y = 0 := by
      by_cases h : y ∈ box (patchRadius k) (anchor k n x)
      · simp [clipped,h,excess,max_eq_right (sub_nonpos.mpr (hu _ h i j))]
      · simp [clipped,h]
    have hzero : tileSum (unit _) k (clipped U (radius k) (box (patchRadius k)
        (anchor k n x)) i j) (anchor k n x) (i,false) (j,false) = 0 := by
      simp [tileSum,hz]
    rw [hzero, add_zero] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (facing f U V x i j) (by norm_num))
    refine large f hu' hlt hc (cutoff hk).2 ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine hh.trans ((add_le_add (add_le_add ht le_rfl) le_rfl).trans_eq ?_)
    unfold area
    exact add_right_comm _ _ _
  have hs (i j) : f.val (front V x i j) ≤ 64*totalPrice f U V x := by
    rcases le_or_gt (front V x i j) t with h|h
    · exact he a b hab _ (front_nn _ _ _ _) (.inl h)
    · exact he i j h _ (front_nn _ _ _ _) (.inr rfl)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hs i j).trans_eq ?_
  simp [Axis]; ring

private theorem multiplicity (H : Finset (Box n)) :
    (∑ x ∈ H, totalPrice f U V x) ≤ 16 * paid f k n U V H := by
  let e (i) (x) := edgePrice f k n U V x i
  let g (i) := ∑ x ∈ Excess.rim H, e i x
  have hh (i j) : (∑ x ∈ H, pairPrice f U V x i j) ≤ g i + g j := by
    unfold pairPrice
    rw [sum_add_distrib]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (show H ⊆ Excess.rim H
      from subset_union_left) (fun _ _ _ => edgePrice_nn _ _ _ _ _)) ?_
    have he : H.image (fun x => x+unit n i) ⊆ Excess.rim H := fun x hx =>
      mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
    refine le_trans (Eq.le ?_) (sum_le_sum_of_subset_of_nonneg (f := e j)
      he (fun _ _ _ => edgePrice_nn _ _ _ _ _))
    rw [sum_image (fun _ _ _ _ h' => add_right_cancel h')]
  have h (i j) : (∑ x ∈ H, (pairPrice f U V x i j + pairPrice f U V x j i)) ≤
      (g i + g j) + (g j + g i) := by
    rw [sum_add_distrib]
    exact add_le_add (hh i j) (hh j i)
  unfold totalPrice
  rw [← reorder]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq ?_
  change _ = 16 * ∑ i, g i
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Axis,Fintype.card_fin]
  push_cast
  ring

theorem paid_mono {H G : Finset (Box n)} (h : G ⊆ H) :
    paid f k n U V G ≤ paid f k n U V H := by
  refine sum_le_sum fun i _ =>
    sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => edgePrice_nn _ _ _ _ _)
  exact union_subset_union h (biUnion_mono fun j _ => image_mono _ h)

private theorem omitted (hk : 1 ≤ k) (H : Finset (Box n))
    (hu : ∀ x ∈ H, ∀ y ∈ box (patchRadius k) (anchor k n x), ∀ i j,
      front U y i j ≤ radius k)
    (hx : ∀ x ∈ H, ¬ ∀ i j, front V x i j ≤ 1 / (2 * adjust k)) :
    faceSum (energy f k) V H + faceSum (higher f) V H ≤ majorant k * paid f k n U V H := by
  have he : faceSum f.val V H ≤ 1024 * ∑ x ∈ H, totalPrice f U V x := by
    rw [faceSum,reorder,mul_sum]
    exact sum_le_sum fun x h => large_site f U V hk (hu x h) (hx x h)
  have hi : faceSum (energy f k) V H + faceSum (higher f) V H ≤ 3 * faceSum f.val V H := by
    simp only [faceSum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
    have hn := front_nn V x i j
    rw [higher]
    linarith only [energy_le f k hn,
      mul_le_mul_of_nonneg_right (front_le V x i j) (f.nonneg hn)]
  linarith only [hi,he,multiplicity f U V H,
    mul_le_mul_of_nonneg_right (majorant_large k) (paid_nn f U V H)]

variable {f g : RadialCost} {r : ℝ} [∀ i, NeZero (n i)]

/-- On small input patches the corrected cost decreases at rate r for
all retained fields. The scaled surplus can be used to charge a whole
range of input sizes in addition to the higher power. -/
theorem descent (hk : 1 ≤ k) (T : f.Comparison g (area k) r) (hr : 3 ≤ area k * r)
    (hcost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x)
    {P : Finset (Box (dilate k n))} {H : Finset (Box n)}
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    faceSum (energy f k) V H + faceSum (higher f) V H + faceSum (higher g) U P +
        faceSum (surplus f g k r) U P / 2 ≤
      r * faceSum (energy g k) U P + 2 * majorant k * paid f k n U V H := by
  let G := H.filter fun x => ∀ i j, front V x i j ≤ 1/(2*adjust k)
  have hg : G ⊆ H := filter_subset _ _
  have hh := reserve U V P G hk T hr hcost (fun x hx => hin _ (hg hx)) hu
  rw [← below f V G (fun x hx => (mem_filter.mp hx).2),
    ← below g U P (fun y hy i j => (hu y hy i j).trans (cutoff hk).1)] at hh
  have hb := omitted f U V hk (H \ G)
    (fun x hx y hy => hu _ (hin x (mem_sdiff.mp hx).1 hy))
    (fun _ hx hc => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hc⟩))
  have ha (a : ℝ → ℝ) : faceSum a V (H \ G) + faceSum a V G = faceSum a V H := by
    unfold faceSum
    simp only [← sum_add_distrib,sum_sdiff hg]
  have hm : 0 ≤ majorant k := by linarith only [majorant_least k]
  linarith only [ha (energy f k),ha (higher f),hb,hh,tangentSum_nn f U V P G,
    mul_le_mul_of_nonneg_left (paid_mono f U V hg) hm,
    mul_le_mul_of_nonneg_left (paid_mono f U V (sdiff_subset : H \ G ⊆ H)) hm]

open Mettapedia.Analysis.RadialCost

theorem power_rate (hk : 1 ≤ k) {p : ℝ} (hp : 3/2 ≤ p) :
    3 ≤ area k * area k ^ (p-2) := by
  have ha := area_large hk
  have hn := area_pos k
  rw [← Real.rpow_add_one hn.ne' (p-2) |>.trans (mul_comm _ _)]
  refine le_trans (b := (area k) ^ ((1:ℝ)/2)) ?_
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (by norm_num) hn.le).mpr (by linarith)

/-- The scaled fine cost agrees with the unmodified power times the
geometric multiplier. -/
theorem power_descent (hk : 1 ≤ k) {p : ℝ} (hp : 3/2 ≤ p) (hp' : p ≤ 2)
    {P : Finset (Box (dilate k n))} {H : Finset (Box n)}
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    let a := power p (by linarith) hp'
    faceSum (energy a k) V H + faceSum (higher a) V H + faceSum (higher a) U P ≤
      area k ^ (p-2) * faceSum (energy a k) U P + 2 * majorant k * paid a k n U V H := by
  let T := power_comparison hp hp' (area_pos k)
  refine le_trans (le_add_of_nonneg_right (div_nonneg (faceSum_nn U (surplus_nn T) P)
    (by norm_num))) (descent U V hk T (power_rate hk hp) ?_ hin hu)
  intro x hx
  exact le_mul_of_one_le_left (Real.rpow_nonneg hx p) (by norm_num)

omit [∀ i, NeZero (n i)] in
theorem clip_compare {t s : ℝ} (ht : 0 ≤ t) (hst : s ≤ 2*t)
    {x : ℝ} : huber s x ≤ 2*huber t x := by
  have hh : huber s x ≤ huber (2*t) x := by
    unfold huber
    exact sub_le_sub_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (by linarith) le_rfl) _) _
  refine hh.trans ?_
  rcases le_total x t with h|h
  · rw [huber_low h]
    linarith only [huber_le_sq (2*t) x,sq_nonneg x]
  rw [huber_high h]
  rcases le_total x (2*t) with h'|h'
  · rw [huber_low h']
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_left h ht,sq_nonneg t]
  rw [huber_high h']
  linarith only [sq_nonneg t]

/-- At every clipping threshold at least a quarter of the high input
cost is available in addition to the changes in energy. -/
theorem clip_descent (hk : 1 ≤ k) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hst : s ≤ 2*t) {P : Finset (Box (dilate k n))} {H : Finset (Box n)}
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    let a := RadialCost.clipped s hs
    let b := RadialCost.clipped t ht
    faceSum (energy a k) V H + faceSum (higher a) V H + faceSum (higher b) U P +
        faceSum (fun u => if t ≤ u then huber t u else 0) U P / 4 ≤
      faceSum (energy b k) U P + 2 * majorant k * paid a k n U V H := by
  let T := clipped_comparison ht hs hst (area_large hk)
  have he := descent U V hk T (by linarith only [area_large hk])
    (fun {_} _ => clip_compare ht hst) hin hu
  rw [one_mul] at he
  refine le_trans (add_le_add le_rfl ?_) he
  simp only [faceSum,sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
  split
  · next hx =>
    simp only [surplus,scaled,RadialCost.clipped,one_mul]
    have hi := huber_gain ht hs hst (area_large hk) hx
    have hh := area_pos k
    field_simp
    linarith only [hi]
  · rw [zero_div]
    exact div_nonneg (surplus_nn T (front_nn U x i j)) (by norm_num)

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial
