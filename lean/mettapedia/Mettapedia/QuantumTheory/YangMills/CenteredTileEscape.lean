import Mettapedia.QuantumTheory.YangMills.CenteredTileSource
import Mettapedia.QuantumTheory.YangMills.CenteredTileGradient

/-!
# Strict contraction on a bounded observation region

An open plaquette extended by zero has an exit along either of its
own directions. Telescoping the norms does not require the gauge
links to be near the identity. Combining this estimate with the
centered tile loss gives a strict energy gain, with separate charges
for fresh input and for the actual kernel discrepancies.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical

namespace Mettapedia.QuantumTheory.YangMills

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box mem_box)

namespace WilsonOpenCurvature

/-- A Dirichlet bound using only exits in the chosen direction. -/
theorem escape {X : Type} [AddCommGroup X] [Fintype X] (a b : X) (U : X → SU2)
    (F : X → ℍ) (m : ℕ) (h : ∀ x, ∃ l ≤ m, F (x + l • a) = 0) :
    energy F ≤ (m : ℝ)^2 * energy (deriv a b U F) := by
  let G := deriv a b U F
  have step (x : X) :
      ‖F x‖^2 ≤ m * ∑ j ∈ range m, ‖G (x + j • a)‖^2 := by
    obtain ⟨l,hl,he⟩ := h x
    have hh : ‖F x‖ ≤ ∑ j ∈ range m, ‖G (x + j • a)‖ := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hl)
        (fun _ _ _ => norm_nonneg _))
      let f (i : ℕ) := ‖F (x + i • a)‖
      have e : ‖F x‖ = ∑ j ∈ range l, (f j - f (j+1)) := by
        rw [sum_range_sub']
        simp [f,he]
      rw [e]
      refine sum_le_sum fun j _ => ?_
      dsimp [f]
      rw [succ_nsmul,← add_assoc]
      rw [← neg_sub]
      exact (neg_le_abs _).trans (diamagnetic a b U F (x+j • a))
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    simpa only [card_range] using
      sq_sum_le_card_mul_sum_sq (s := range m) (f := fun j => ‖G (x+j • a)‖)
  refine (sum_le_sum (s := univ) (fun x _ => step x)).trans ?_
  have tr (j : ℕ) : ∑ x, ‖G (x+j • a)‖^2 = energy G :=
    Equiv.sum_comp (Equiv.addRight (j • a)) (fun x => ‖G x‖^2)
  rw [← mul_sum,sum_comm]
  simp only [tr,sum_const,card_range,nsmul_eq_mul]
  rw [sq,mul_assoc]

end WilsonOpenCurvature

namespace CenteredTileBound.Exchange

variable {k r : ℕ} {n : Axis → ℕ}

theorem box_exit (c x : Box n) (i : Axis) (hr : 2*r+1 < n i) :
    ∃ l ≤ 2*r+1, x + l • unit n i ∉ box r c := by
  by_cases hx : x ∈ box r c
  · obtain ⟨z,hz,he⟩ := mem_box.mp hx
    have hi := abs_le.mp (hz i)
    let l := ((r:ℤ)+1-z i).toNat
    have hl : (l:ℤ) = r+1-z i := Int.toNat_of_nonneg (by omega)
    refine ⟨l,by omega,fun h => ?_⟩
    obtain ⟨w,hw,hf⟩ := mem_box.mp h
    have ho := hf i
    simp only [Pi.add_apply,Pi.smul_apply,unit,ite_true,he,
      add_assoc,add_right_inj] at ho
    rw [nsmul_eq_mul,mul_one,← Int.cast_natCast,← Int.cast_add,ZMod.intCast_eq_intCast_iff_dvd_sub] at ho
    have hi' := abs_le.mp (hw i)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ho (by omega)
    omega
  exact ⟨0,Nat.zero_le _,by simpa using hx⟩

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n)) [∀ i, NeZero (n i)]

theorem in_plane_poincare {c : Box n} (hr : ∀ i, 2*r+1 < n i) (hh : H ⊆ box r c) :
    faces V H 2 ≤ ((2*r+1 : ℕ) : ℝ)^2 *
      ∑ i, ∑ j, WilsonOpenCurvature.plane (unit n) V (maskedFace V H) i j := by
  unfold faces
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have he : ∑ x ∈ H, front V x i j ^ 2 =
      WilsonOpenCurvature.energy (maskedFace V H i j) := by
    simp only [WilsonOpenCurvature.energy,maskedFace,observed_norm,ite_pow,
      zero_pow (by decide : 2 ≠ 0),sum_ite_mem,univ_inter]
  rw [he]
  refine WilsonOpenCurvature.escape _ _ _ _ _ fun x => ?_
  obtain ⟨l,hl,hx⟩ := box_exit c x i (hr i)
  exact ⟨l,hl,ite_eq_right (fun h => hx (hh h))⟩

def escapeCost (k r : ℕ) :=
  ((2*r+1 : ℕ) : ℝ)^2 *
    (48*coefficient k*(1+correction k)+24+24*stripFactor k*(1+16*overlap k))

def retention (k r : ℕ) := escapeCost k r / (1 + escapeCost k r)

theorem escapeCost_pos (k r : ℕ) : 0 < escapeCost k r := by
  have := coefficient_pos k
  have := correction_pos k
  have := strip_nn k
  unfold escapeCost overlap
  positivity

theorem retention_bounds (k r : ℕ) : 0 < retention k r ∧ retention k r < 1 := by
  have := escapeCost_pos k r
  exact ⟨div_pos this (by positivity),
    (div_lt_one (show 0 < 1+escapeCost k r by positivity)).mpr (by linarith)⟩

private theorem combine {e w z d t b c g : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hg : 0 ≤ g) (ht : 0 ≤ t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) {S : ℝ}
    (hd : e-g*w+d/4 ≤ S) (hx : e+w+z+t ≤ S)
    (hp : e ≤ m*(12*c*d+24*t+24*b*(w+16*(l*z)))) :
    e ≤ (m*(48*c*(1+g)+24+24*b*(1+16*l))) * (S-e) := by
  have ho : d ≤ 4*(1+g)*(S-e) := by
    linarith only [hd,hx,hz,ht,mul_le_mul_of_nonneg_left
      (show w ≤ S-e by linarith only [hx,hz,ht]) hg]
  have hi : w+16*(l*z) ≤ (1+16*l)*(S-e) := by
    linarith only [hx,hz,ht,mul_le_mul_of_nonneg_left
      (show z ≤ S-e by linarith only [hx,hw,ht]) hl]
  refine hp.trans ?_
  rw [mul_assoc m _ (S-e)]
  apply mul_le_mul_of_nonneg_left _ hm
  linarith only [hx,hw,hz,mul_le_mul_of_nonneg_left ho hc,mul_le_mul_of_nonneg_left hi hb]

theorem strict_descent (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k)
    {c : Box n} (hr : ∀ i, 2*r+1 < n i) (hh : H ⊆ box r c) :
    energy k V H ≤ retention k r *
      (energy k U P + (localFactor k + 1281) * incidences k n U V H) := by
  have he := (energy_sandwich V H k).2
  have hv := reserve U V P H hk hin (radius_pos k).le (limits k).1 (limits k).2.1 hu
  rw [← energy_eq U P (k := k) (fun y hy i j => (hu y hy i j).trans (limits k).2.2.1)] at hv
  have hn := incidences_nn U V H
  have hs := descent U V hk hin hu
  have hw := faces_nn V H 3
  have hz := faces_nn U P 3
  have hp := he.trans ((in_plane_poincare V H hr hh).trans (mul_le_mul_of_nonneg_left
    (masked_gradient U V P H hk hin (fun y hy i j => (hu y hy i j).trans (limits k).1))
    (sq_nonneg _)))
  let S := energy k U P + (localFactor k + 1281) * incidences k n U V H
  have hl : energy k V H ≤ escapeCost k r*(S-energy k V H) := by
    exact combine hw hz (correction_pos k).le hn
      (strip_nn k) (coefficient_pos k).le (by unfold overlap; positivity) (sq_nonneg _)
      (by unfold S; linarith only [hv,he,hn,mul_nonneg (correction_pos k).le hw])
      (by unfold S; linarith only [hs]) hp
  change energy k V H ≤ escapeCost k r / (1+escapeCost k r) * S
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [escapeCost_pos k r])]
  linarith only [hl]

def exteriorCost (k : ℕ) := 1 + (128 / (radius k)^2) * overlap k

def discrepancyCost (k : ℕ) := 16 * (localFactor k + 1281)

omit [∀ i, NeZero (n i)] in
theorem density_le (k : ℕ) (x : Box n) : density k V x ≤ 64 := by
  have hb (i j : Axis) : corrected k (front V x i j) ≤ 4 := by
    refine (corrected_le k (front_nn _ _ _ _)).trans ?_
    exact (pow_le_pow_left₀ (front_nn _ _ _ _) (front_le _ _ _ _) 2).trans (by norm_num)
  exact (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) fun j _ => hb i j)).trans (by norm_num [Axis])

private theorem outside (R G : Finset (Box (dilate k n))) (B : Finset (Box n))
    (hr : R ⊆ G) (hg : ∀ y ∈ P, y ∉ G → ∃ i j, radius k < front U y i j)
    (hin : ∀ x ∈ B, box (patchRadius k) (anchor k n x) ⊆ P)
    (hb : ∀ x ∈ B, ¬ box (patchRadius k) (anchor k n x) ⊆ G) :
    energy k V B ≤ (128/(radius k)^2)*overlap k * energy k U (P \ R) := by
  let f y := if y ∈ P \ R then density k U y else 0
  have hf (y) : 0 ≤ f y := by unfold f; split <;> [apply density_nn; exact le_rfl]
  have hb' (x) (hx : x ∈ B) :
      density k V x ≤ (128/(radius k)^2) * ∑ y ∈ box (patchRadius k) (anchor k n x), f y := by
    obtain ⟨y,hy,hy'⟩ := not_subset.mp (hb x hx)
    have hP := hin x hx hy
    obtain ⟨i,j,hij⟩ := hg y hP hy'
    have hR : y ∈ P \ R := mem_sdiff.mpr ⟨hP,fun h => hy' (hr h)⟩
    have hl := (lower U k y i j).trans (show density k U y ≤ f y from (ite_eq_left hR).symm.le)
    have hm := hl.trans (single_le_sum (f := f) (fun y _ => hf y) hy)
    refine (density_le V k x).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (radius_pos k) 2)]
    linarith only [hm,pow_le_pow_left₀ (radius_pos k).le hij.le 2]
  refine (sum_le_sum hb').trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc := congestion (n := n) (patchRadius k) k f hf
  have he : ∑ y, f y = energy k U (P \ R) := by
    simp only [f,sum_ite_mem,univ_inter,energy]
  rw [he] at hc
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => sum_nonneg fun y _ => hf y)).trans hc

/-- Only chords on the chosen input region need to be small. The
exterior and the output field are unrestricted. The exterior price
and discrepancy price are independent even of the observation radius. -/
theorem local_contraction (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (R : Finset (Box (dilate k n))) (hr : R ⊆ P)
    (hu : ∀ y ∈ R, ∀ i j, front U y i j ≤ radius k)
    {c : Box n} (hn : ∀ i, 2*r+1 < n i) (hh : H ⊆ box r c) :
    energy k V H ≤ retention k r * energy k U R +
      exteriorCost k * energy k U (P \ R) + discrepancyCost k * patchNoise k n U V H := by
  let G := P.filter fun y => ∀ i j, front U y i j ≤ radius k
  let L := H.filter fun x => box (patchRadius k) (anchor k n x) ⊆ G
  have hl : L ⊆ H := filter_subset _ _
  have hg : G ⊆ P := filter_subset _ _
  have h₁ := strict_descent U V G L hk (fun x hx => (mem_filter.mp hx).2)
    (fun y hy => (mem_filter.mp hy).2) hn (hl.trans hh)
  have h₂ := outside U V P R G (H \ L)
    (fun y hy => mem_filter.mpr ⟨hr hy,hu y hy⟩)
    (by
      intro y hy h
      by_contra! h'
      exact h (mem_filter.mpr ⟨hy,h'⟩))
    (fun x hx => hin _ (mem_sdiff.mp hx).1)
    (fun x hx h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  have hm : energy k U G ≤ energy k U (P \ R) + energy k U R := by
    rw [energy,energy,energy,sum_sdiff hr]
    exact sum_le_sum_of_subset_of_nonneg hg (fun x _ _ => density_nn _ _ x)
  have hp := (toll_mono U V hl).trans (multiplicity U V H)
  have he : energy k V (H \ L) + energy k V L = energy k V H := sum_sdiff hl
  have h₃ : 0 ≤ energy k U (P \ R) + (localFactor k+1281)*incidences k n U V L :=
    add_nonneg (sum_nonneg fun x _ => density_nn _ _ x)
      (mul_nonneg (by linarith only [local_pos k]) (incidences_nn _ _ _))
  obtain ⟨hpos,hlt⟩ := retention_bounds k r
  unfold exteriorCost discrepancyCost
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left hm hpos.le,
    mul_le_of_le_one_left h₃ hlt.le,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ localFactor k + 1281 by linarith only [local_pos k])]

open MeasureTheory
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonForwardNoise (History)

/-- A fractional test of the actual normalized kernel. The fraction
applies also to the logarithmic price for tested links, so it can be
summed along a geometrically discounted sequence. -/
theorem conditional_contraction (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (R : Finset (Box (dilate k n))) (hr : R ⊆ P)
    (hu : ∀ y ∈ R, ∀ i j, front U y i j ≤ radius k)
    {c : Box n} (hn : ∀ i, 2*r+1 < n i) (hh : H ⊆ box r c)
    {s t δ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hst : t * discrepancyCost k ≤ δ * (s/4)) :
    (∫ V, Real.exp (t * energy k V H) * (rectangle k n).density s (V,U)) ≤
      Real.exp (t * (retention k r * energy k U R + exteriorCost k * energy k U (P \ R))
        + δ * logPrice H) := by
  let G := (forward k n U hs).half (tollLinks H)
  let A := t * (retention k r * energy k U R + exteriorCost k * energy k U (P \ R))
            + δ * logPrice H
  let D := fun V => (rectangle k n).density s (V,U)
  have hc : Continuous D :=
    ((rectangle k n).density s).continuous.comp (continuous_id.prodMk continuous_const)
  have hh' (V) : Real.exp (t * energy k V H) * D V ≤
      Real.exp A * (δ * G.reduced.density V + (1-δ)*D V) := by
    have hg : Real.exp (G.score V) * D V ≤ G.reduced.density V := G.domination V
    have ha := convexOn_exp.2 (Set.mem_univ (G.score V)) (Set.mem_univ 0)
      hδ (sub_nonneg.mpr hδ') (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at ha
    have hd : 0 ≤ D V := ((rectangle k n).density_pos s (V,U)).le
    have he : t * energy k V H ≤ A + δ*G.score V := by
      have hl := local_contraction U V P H hk hin R hr hu hn hh
      unfold A G
      rw [score_eq]
      linarith only [mul_le_mul_of_nonneg_left hl ht,
        mul_le_mul_of_nonneg_right hst (noise_nn V H U)]
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hd).trans ?_
    rw [Real.exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right ha hd).trans ?_
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hg hδ) le_rfl
  have h₁ := (integrable_continuous_fun volume G.reduced.density.continuous).const_mul δ
  have h₂ := (integrable_continuous_fun volume hc).const_mul (1-δ)
  have h₃ : Continuous (fun V => energy k V H) := by
    unfold energy density corrected
    fun_prop
  refine (integral_mono (integrable_continuous_fun _
    ((continuous_const.mul h₃).rexp.mul hc)) ((h₁.add h₂).const_mul (Real.exp A)) hh').trans_eq ?_
  have hν : (∫ V, G.reduced.density V) = 1 := by
    rw [volume_pi]
    exact G.reduced.normalized
  have hD : (∫ V, D V) = 1 := (rectangle k n).normalized s U
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,hν,hD]
  change _ = Real.exp A
  ring

end CenteredTileBound.Exchange
end Mettapedia.QuantumTheory.YangMills
