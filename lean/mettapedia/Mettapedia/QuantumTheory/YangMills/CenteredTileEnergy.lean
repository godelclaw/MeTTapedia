import Mettapedia.QuantumTheory.YangMills.CenteredTileReserve
import Mettapedia.QuantumTheory.YangMills.CenteredExcess

/-!
# Corrected energy with unrestricted retained field

Keep at least half the quadratic energy on every face. On a site with a
large output chord one of the four-edge noise sums must be large. This
pays for all directions at that site, even when the path mean vanishes.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable {k : ℕ} {n : Axis → ℕ}

def radius (k : ℕ) :=
  min 1 (min (1 / (16*(correction k + neighborhoodFactor k)))
    (1 / (4*correction k * (1+area k+err k 1))))

theorem radius_pos (k : ℕ) : 0 < radius k := by
  have ha := correction_pos k
  have hb := neighborhood_nn k
  have hc := area_pos k
  have he : 0 ≤ err k 1 := by unfold err; positivity
  unfold radius
  positivity

theorem limits (k : ℕ) :
    radius k ≤ 1 ∧ 4 * radius k * (correction k + neighborhoodFactor k) ≤ 1/4 ∧
    radius k ≤ 1 / (2 * correction k) ∧
    area k * radius k + err k (radius k) ≤ 1 / (2 * correction k) / 2 := by
  have ha := correction_pos k
  have hb := neighborhood_nn k
  have hc := area_pos k
  have he : 0 ≤ err k 1 := by unfold err; positivity
  have h0 := (radius_pos k).le
  have h1 : radius k ≤ 1 := min_le_left _ _
  have h2 := (le_div_iff₀ (show 0 < 16*(correction k+neighborhoodFactor k) by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _) : radius k ≤ _)
  have h3 := (le_div_iff₀ (show 0 < 4*correction k*(1+area k+err k 1) by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _) : radius k ≤ _)
  change radius k * _ ≤ _ at h2 h3
  have h4 : err k (radius k) ≤ err k 1 * radius k := by
    have hh : radius k ^ 2 ≤ radius k := by nlinarith
    unfold err
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (4*(k:ℝ)*(2*k+1)))]
  refine ⟨h1, by linarith only [h2], (le_div_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith only [h2,mul_nonneg h0 hb]
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [h3,mul_le_mul_of_nonneg_left h4 ha.le,mul_nonneg ha.le h0]

def corrected (k : ℕ) (u : ℝ) := max (u^2/2) (u^2 - correction k*u^3)

theorem corrected_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : corrected k u ≤ u^2 := by
  have := correction_pos k
  exact max_le (by nlinarith) (sub_le_self _ (by positivity))

theorem corrected_eq {u : ℝ} (h : u ≤ 1/(2*correction k)) :
    corrected k u = u^2 - correction k*u^3 := by
  have := correction_pos k
  exact max_eq_right (by
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp h) (sq_nonneg u)])

def density (k : ℕ) (V : Field (Box n) SU2) (x : Box n) :=
  ∑ i, ∑ j, corrected k (front V x i j)

def energy (k : ℕ) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ x ∈ H, density k V x

theorem corrected_nn (k : ℕ) (u : ℝ) : 0 ≤ corrected k u :=
  le_trans (by positivity : 0 ≤ u^2/2) (le_max_left _ _)

theorem density_nn (k : ℕ) (V : Field (Box n) SU2) (x : Box n) : 0 ≤ density k V x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => corrected_nn _ _

theorem reorder (H : Finset (Box n)) (f : Axis → Axis → Box n → ℝ) :
    (∑ i, ∑ j, ∑ x ∈ H, f i j x) = ∑ x ∈ H, ∑ i, ∑ j, f i j x := by
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem energy_eq (V : Field (Box n) SU2) (H : Finset (Box n))
    (h : ∀ x ∈ H, ∀ i j, front V x i j ≤ 1/(2*correction k)) :
    energy k V H = faces V H 2 - correction k * faces V H 3 := by
  unfold energy density faces
  rw [reorder,reorder,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [corrected_eq (h x hx _ _),sum_sub_distrib,← mul_sum]

theorem lower (V : Field (Box n) SU2) (k : ℕ) (x : Box n) (i j : Axis) :
    (front V x i j)^2/2 ≤ density k V x := by
  have h (i j : Axis) : 0 ≤ corrected k (front V x i j) := corrected_nn _ _
  refine (le_max_left _ _).trans ((single_le_sum (f := fun b => corrected k (front V x i b))
    (fun b _ => h i b) (mem_univ j)).trans ?_)
  exact single_le_sum (f := fun a => ∑ b, corrected k (front V x a b))
    (fun _ _ => sum_nonneg fun _ _ => h _ _) (mem_univ i)


theorem energy_sandwich (V : Field (Box n) SU2) (H : Finset (Box n)) (k : ℕ) :
    faces V H 2 / 2 ≤ energy k V H ∧ energy k V H ≤ faces V H 2 := by
  unfold faces energy density
  rw [reorder]
  simp only [sum_div]
  exact ⟨sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_max_left _ _,
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      corrected_le k (front_nn _ _ _ _)⟩

def toll (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) :=
  ∑ i, ∑ j, (localNoise k n U V x i j + localNoise k n U V x j i)

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

theorem local_nn (x : Box n) (i j : Axis) : 0 ≤ localNoise k n U V x i j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem toll_nn (x : Box n) : 0 ≤ toll k n U V x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (local_nn _ _ _ _ _) (local_nn _ _ _ _ _)

theorem toll_le (x : Box n) (i j : Axis) :
    localNoise k n U V x i j + localNoise k n U V x j i ≤ toll k n U V x := by
  let f (a b) := localNoise k n U V x a b + localNoise k n U V x b a
  have hn (a b) : 0 ≤ f a b := add_nonneg (local_nn _ _ _ _ _) (local_nn _ _ _ _ _)
  exact (single_le_sum (f := f i) (fun b _ => hn i b) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, f a b)
      (fun a _ => sum_nonneg fun _ _ => hn _ _) (mem_univ i))

private theorem large {t u v r a b c d : ℝ} (hu : 0 ≤ u) (ht : t < v)
    (hs : u ≤ t ∨ u = v) (hr : r ≤ t/2) (h : v ≤ r + (a+b+(c+d))) :
    u^2 ≤ 16*(a^2+b^2+(c^2+d^2)) := by
  have h1 : u ≤ 2*(a+b+(c+d)) := by rcases hs with h'|h' <;> linarith
  nlinarith only [pow_le_pow_left₀ hu h1 2, sq_nonneg (a-b), sq_nonneg (c-d),
    sq_nonneg (a+b-(c+d))]

theorem large_site {x : Box n}
    (hu : ∀ y ∈ box (patchRadius k) (anchor k n x), ∀ i j, front U y i j ≤ radius k)
    (hx : ¬ ∀ i j, front V x i j ≤ 1 / (2 * correction k)) :
    density k V x ≤ 256*toll k n U V x := by
  push Not at hx
  obtain ⟨a,b,hab⟩ := hx
  let t := 1/(2*correction k)
  have he (i j) (hlt : t < front V x i j) (u : ℝ) (hu' : 0 ≤ u) (hc : u ≤ t ∨ u = front V x i j) :
      u^2 ≤ 16*toll k n U V x := by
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
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (toll_le U V x i j) (by norm_num))
    refine large hu' hlt hc (limits k).2.2.2 ?_
    refine hh.trans ((add_le_add (add_le_add ht le_rfl) le_rfl).trans_eq ?_)
    unfold area
    exact add_right_comm _ _ _
  have hs (i j) : corrected k (front V x i j) ≤ 16*toll k n U V x := by
    refine (corrected_le k (front_nn _ _ _ _)).trans ?_
    rcases le_or_gt (front V x i j) t with h|h
    · exact he a b hab _ (front_nn _ _ _ _) (.inl h)
    · exact he i j h _ (front_nn _ _ _ _) (.inr rfl)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hs i j).trans_eq ?_
  simp [Axis]; ring


theorem toll_sum (H : Finset (Box n)) :
    incidences k n U V H = ∑ x ∈ H, toll k n U V x := reorder _ _

theorem toll_mono {H G : Finset (Box n)} (h : G ⊆ H) :
    incidences k n U V G ≤ incidences k n U V H := by
  rw [toll_sum,toll_sum]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => toll_nn _ _ _

theorem incidences_nn (H : Finset (Box n)) : 0 ≤ incidences k n U V H := by
  rw [toll_sum]
  exact sum_nonneg fun _ _ => toll_nn _ _ _

variable [∀ i, NeZero (n i)]

theorem credit (hk : 1 ≤ k)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n))
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    faces U P 3 + faces V H 3 ≤ dissipation k n U V P H / 4 +
      (correction k/16)*faces V H 3 := by
  have ha : 32 ≤ correction k := by
    have hl : 1 ≤ localFactor k := by
      have hh := coefficient_pos k
      have hs := strip_nn k
      unfold localFactor
      linarith only [hh,hs,mul_nonneg hh.le (sq_nonneg (stripFactor k))]
    unfold correction
    linarith only [hl,neighborhood_nn k]
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => sum_cubic U V P H (radius_pos k).le hu i j))
  simp only [sum_add_distrib,← mul_sum] at h
  have hfrac : 8/area k ≤ 1 := (div_le_one (area_pos _)).mpr (by linarith [area_large hk])
  have hd : 4*radius k ≤ 1/4 :=
    le_trans (le_mul_of_one_le_right (by have := radius_pos k; positivity)
      (by linarith only [ha,neighborhood_nn k] : 1 ≤ correction k+neighborhoodFactor k))
      (limits k).2.1
  have hh : faces U P 3 ≤ 8/area k*faces V H 3 + 4*radius k*dissipation k n U V P H := h
  linarith only [hh,mul_le_mul_of_nonneg_right hfrac (faces_nn V H 3),
    mul_le_mul_of_nonneg_right hd (dissipation_nn U V P H),
    mul_le_mul_of_nonneg_right ha (faces_nn V H 3)]

omit [∀ i, NeZero (n i)] in
theorem cubic_le (k : ℕ) (H : Finset (Box n)) : faces V H 3 ≤ 4*energy k V H := by
  refine le_trans (b := 2*faces V H 2) ?_ (by linarith only [(energy_sandwich V H k).1])
  unfold faces
  simp only [mul_sum]
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun x _ => ?_
  rw [pow_succ]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (front_le _ _ _ _) (sq_nonneg _)

theorem descent (hk : 1 ≤ k)
    {P : Finset (Box (dilate k n))} {H : Finset (Box n)}
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    energy k V H + faces U P 3 + faces V H 3 ≤
      energy k U P + (localFactor k + 1280) * incidences k n U V H := by
  let G := H.filter fun x => ∀ i j, front V x i j ≤ 1 / (2 * correction k)
  have hg : G ⊆ H := filter_subset _ _
  have hh := reserve U V P G hk (fun x hx => hin _ (hg hx))
    (radius_pos k).le (limits k).1 (limits k).2.1 hu
  have he : energy k V G + faces U P 3 + faces V G 3 ≤
      energy k U P + localFactor k * incidences k n U V H := by
    rw [energy_eq V G (fun x hx => (mem_filter.mp hx).2),
      energy_eq U P (fun y hy i j => (hu y hy i j).trans (limits k).2.2.1)]
    linarith only [hh,credit U V hk P G hu,
      mul_le_mul_of_nonneg_left (toll_mono U V hg) (local_pos k).le]
  have hb : energy k V (H \ G) ≤ 256 * incidences k n U V H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (toll_mono U V (sdiff_subset : H \ G ⊆ H)) (by norm_num))
    rw [toll_sum,mul_sum]
    refine sum_le_sum fun x hx => large_site U V ?_ ?_
    · exact fun y hy => hu _ (hin x (mem_sdiff.mp hx).1 hy)
    · exact fun hc => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hc⟩)
  have ha : energy k V (H \ G) + energy k V G = energy k V H := sum_sdiff hg
  have hf : faces V (H \ G) 3 + faces V G 3 = faces V H 3 := by
    unfold faces
    simp only [← sum_add_distrib,sum_sdiff hg]
  linarith only [ha,hb,he,hf,cubic_le V k (H \ G)]

def patchNoise (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ x ∈ Excess.rim H, noise (rectangle k n) U V x i ^2

omit [∀ i, NeZero (n i)] in
theorem multiplicity (H : Finset (Box n)) :
    incidences k n U V H ≤ 16 * patchNoise k n U V H := by
  let f (i) (x) := noise (rectangle k n) U V x i ^2
  let g (i) := ∑ x ∈ Excess.rim H, f i x
  have hh (i j) : (∑ x ∈ H, localNoise k n U V x i j) ≤ g i + g j := by
    unfold localNoise
    rw [sum_add_distrib]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (show H ⊆ Excess.rim H
      from subset_union_left) (fun _ _ _ => sq_nonneg _)) ?_
    have he : H.image (fun x => x+unit n i) ⊆ Excess.rim H := fun x hx =>
      mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
    refine le_trans (Eq.le ?_) (sum_le_sum_of_subset_of_nonneg (f := f j)
      he (fun _ _ _ => sq_nonneg _))
    rw [sum_image (fun _ _ _ _ h' => add_right_cancel h')]
  have h (i j) : (∑ x ∈ H, (localNoise k n U V x i j + localNoise k n U V x j i)) ≤
      (g i + g j) + (g j + g i) := by
    rw [sum_add_distrib]
    exact add_le_add (hh i j) (hh j i)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq ?_
  change _ = 16 * ∑ i, g i
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Axis,Fintype.card_fin]
  push_cast
  ring

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
