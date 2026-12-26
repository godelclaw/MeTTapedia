import Mettapedia.QuantumTheory.YangMills.CenteredTileEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonOpenCurvature

/-!
# Four-direction variation paid by a centered Wilson step

Use the common tile at the two ends of an edge. Replacing the straight
transports by the actual ones costs noise squares and local curvature
cubes. The open Bianchi identity supplies the two transverse directions.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open SU2WilsonCoordinates (quaternion norm_quaternion)

variable {k : ℕ} {n : Axis → ℕ}
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

private theorem edge_distance (x : Box n) (i : Axis) :
    ‖quaternion (V (x,i)) - quaternion (transfer k n U x i)‖^2 ≤
      2 * noise (rectangle k n) U V x i ^2 + 4 * dispersion k n U x i := by
  let m := mid (paths k) (pathAt k n U x i)
  let a := quaternion (V (x,i))
  let b := quaternion (transfer k n U x i)
  have he : ‖a-m‖^2 ≤ noise (rectangle k n) U V x i ^2 + dispersion k n U x i :=
    (inc U V x i).2
  have hh : ‖m-b‖^2 ≤ dispersion k n U x i := by
    unfold dispersion spread gap
    rw [fluctuation (paths_available k)]
    exact le_add_of_nonneg_left (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _)
      (norm_mid (paths_available k) _)))
  have hl := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a m b) 2
  change ‖a-b‖^2 ≤ _
  nlinarith only [he,hh,hl,sq_nonneg (‖a-m‖-‖m-b‖)]

private theorem times_face {w v d N S : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hn : 0 ≤ N) (hs : 0 ≤ S)
    (hw : w^2 ≤ 2*N + 4*S*d^2) :
    3 * (w*v)^2 ≤ 24*N + 12*S*(v^3+d^3) := by
  have hl : d^2*v^2 ≤ v^3+d^3 := by
    nlinarith only [sq_nonneg (v^2-d^2),mul_le_mul_of_nonneg_right hv' (pow_nonneg hv 3),
      mul_le_mul_of_nonneg_right hd' (pow_nonneg hd 3),pow_nonneg hd 3]
  nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg v),
    mul_le_mul_of_nonneg_left hl hs, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' 2) hn]

private theorem split_edge (a b u v x y : ℍ) :
    ‖a*y-x*b‖^2 ≤ 3*‖x*v-u*y‖^2 + 3*(‖a-u‖*‖y‖)^2 + 3*(‖b-v‖*‖x‖)^2 := by
  have he : a*y-x*b = - (x*v-u*y) + (a-u)*y - x*(b-v) := by noncomm_ring
  rw [he]
  have hl := (norm_sub_le (-(x*v-u*y)+(a-u)*y) (x*(b-v))).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [norm_neg,norm_mul,norm_mul,mul_comm ‖x‖] at hl
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,
    sq_nonneg (‖x*v-u*y‖-‖a-u‖*‖y‖),sq_nonneg (‖x*v-u*y‖-‖b-v‖*‖x‖),
    sq_nonneg (‖a-u‖*‖y‖-‖b-v‖*‖x‖)]

variable (P : Finset (Box (dilate k n))) (H : Finset (Box n)) [∀ i, NeZero (n i)]

def localPrice (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) (d : Box n → ℝ)
    (x : Box n) (i j : Axis) :=
  if x ∈ H then 24 * localNoise k n U V x i j +
    12*stripFactor k*((front V x i j)^3+d x^3) else 0

def maskedFace {n : Axis → ℕ} (V : Field (Box n) SU2) (H : Finset (Box n))
    (i j : Axis) (x : Box n) := observed V H x i j

omit [∀ i, NeZero (n i)] in
theorem maskedFace_skew (i j : Axis) : maskedFace V H i j = -maskedFace V H j i :=
  funext fun _ => observed_swap V H _ _ _

omit [∀ i, NeZero (n i)] in
private theorem price_nn {d : Box n → ℝ} (hd : ∀ x ∈ H, 0 ≤ d x)
    (x : Box n) (i j : Axis) : 0 ≤ localPrice k n U V H d x i j := by
  unfold localPrice
  split
  · rename_i hx
    have := hd x hx
    have := strip_nn k
    have := front_nn V x i j
    unfold localNoise
    positivity
  exact le_rfl


omit [∀ i, NeZero (n i)] in
private theorem pair_payment {d : Box n → ℝ}
    (hd : ∀ x ∈ H, 0 ≤ d x ∧ d x ≤ 1 ∧ localBound (unit _) (anchor k n x) k U (d x))
    (x : Box n) (i j : Axis) (hx : x ∈ H) (hy : x + unit n j ∈ H) :
    let y := x + unit n j
    3 * (‖quaternion (V (x,j)) - quaternion (transfer k n U x j)‖ *
      ‖observed V H y i j‖)^2 +
    3 * (‖quaternion (V (y+unit n i,j)) - quaternion (transfer k n U (y+unit n i) j)‖ *
      ‖observed V H x i j‖)^2 ≤
      localPrice k n U V H d x j i + localPrice k n U V H d y i j := by
  let y := x + unit n j
  have ha := spread_le U (hd x hx).1 (hd x hx).2.2 (y := x)
    ⟨[],by simp,by simp [lengthVec]⟩ j
  have hb := spread_le U (hd y hy).1 (hd y hy).2.2 (y := y+unit n i)
    ⟨cross k (i,false), by simp [cross], by
      rw [show anchor k n (y+unit n i) = anchor k n y + vector (unit _) k (i,false)
        from (rectangle k n).step y i]
      simp [cross,lengthVec,CenteredWords.vector]⟩ j
  have hw (z : Box n) (q : ℝ) (hz : dispersion k n U z j ≤ stripFactor k*q^2) :
      ‖quaternion (V (z,j)) - quaternion (transfer k n U z j)‖^2 ≤
        2*noise (rectangle k n) U V z j ^2 + 4*stripFactor k*q^2 := by
    linarith only [edge_distance U V z j,hz]
  have h₁ := times_face (front_nn V y i j) (front_le V y i j)
    (hd x hx).1 (hd x hx).2.1 (sq_nonneg _) (strip_nn k) (hw x _ ha)
  have h₂ := times_face (front_nn V x i j) (front_le V x i j)
    (hd y hy).1 (hd y hy).2.1 (sq_nonneg _) (strip_nn k) (hw (y+unit n i) _ hb)
  dsimp only
  simp only [observed_norm,localPrice,ite_eq_left hx,ite_eq_left hy,localNoise]
  rw [front_swap V x i j]
  unfold y at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg (noise (rectangle k n) U V (x+unit n j) i)]

omit [∀ i, NeZero (n i)] in
theorem in_plane (hk : 1 ≤ k) {d : Box n → ℝ}
    (hd : ∀ x ∈ H, 0 ≤ d x ∧ d x ≤ 1 ∧ localBound (unit _) (anchor k n x) k U (d x))
    (x : Box n) (i j : Axis) :
    let y := x + unit n j
    ‖WilsonOpenCurvature.diff (unit n) V (maskedFace V H) j i j x‖^2 ≤
      6 * coefficient k * (loss k n U V P H x i j + loss k n U V P H y i j) +
      (localPrice k n U V H d x j i + localPrice k n U V H d y i j) := by
  let y := x+unit n j
  let a := quaternion (V (x,j))
  let b := quaternion (V (y+unit n i,j))
  let u := quaternion (transfer k n U x j)
  let v := quaternion (transfer k n U (y+unit n i) j)
  let f := observed V H x i j
  let g := observed V H y i j
  let L := loss k n U V P H x i j + loss k n U V P H y i j
  have he : ‖f*v-u*g‖^2 ≤ 2*coefficient k*L := by
    have hc := compare_straight (unit _) U P (anchor k n x) (i,false) j hk f g
    have hs (x : Box n) (i : Axis) : anchor k n (x+unit n i) =
        anchor k n x + vector (unit _) k (i,false) := (rectangle k n).step _ _
    dsimp only at hc
    rw [← hs x j, ← hs (x+unit n j) i] at hc
    exact hc
  have hh : WilsonOpenCurvature.diff (unit n) V (maskedFace V H) j i j x = a*g-f*b := by
    simp only [WilsonOpenCurvature.diff,WilsonOpenCurvature.deriv,WilsonOpenCurvature.bracket,
      WilsonOpenCurvature.link,WilsonOpenCurvature.axisField,maskedFace,a,b,f,g,y,
      add_comm (unit n i) (unit n j),add_assoc]
  dsimp only
  rw [hh]
  change _ ≤ 6*coefficient k*L + (localPrice k n U V H d x j i + localPrice k n U V H d y i j)
  by_cases hm : x ∈ H ∧ y ∈ H
  · have hc : 3*(‖a-u‖*‖g‖)^2 + 3*(‖b-v‖*‖f‖)^2 ≤
        localPrice k n U V H d x j i + localPrice k n U V H d y i j :=
      pair_payment U V H hd x i j hm.1 hm.2
    linarith only [split_edge a b u v f g,he,hc]
  have h0 : ‖a*g-f*b‖^2 = ‖f*v-u*g‖^2 := by
    rcases not_and_or.mp hm with hx|hy
    · have h : f = 0 := ite_eq_right hx
      simp only [h,zero_mul,sub_zero,zero_sub,norm_neg,norm_mul,a,u,norm_quaternion]
    · have h : g = 0 := ite_eq_right hy
      simp only [h,mul_zero,sub_zero,zero_sub,norm_neg,norm_mul,b,v,norm_quaternion]
  have hn := price_nn U V H (d := d) (fun z hz => (hd z hz).1)
  linarith only [he,h0,sq_nonneg ‖f*v-u*g‖,hn x j i,hn y i j]


private theorem on_plane (hk : 1 ≤ k) {d : Box n → ℝ}
    (hd : ∀ x ∈ H, 0 ≤ d x ∧ d x ≤ 1 ∧ localBound (unit _) (anchor k n x) k U (d x))
    (i j : Axis) :
    WilsonOpenCurvature.plane (unit n) V (maskedFace V H) j i ≤
      12*coefficient k * (∑ x, loss k n U V P H x i j) +
      24*(∑ x ∈ H, (localNoise k n U V x i j + localNoise k n U V x j i)) +
      24*stripFactor k*((∑ x ∈ H, (front V x i j)^3)+∑ x ∈ H, d x^3) := by
  have ht (f : Box n → ℝ) : ∑ x, f (x+unit n j) = ∑ x, f x := Equiv.sum_comp
    (Equiv.addRight (unit n j)) f
  have hs : WilsonOpenCurvature.plane (unit n) V (maskedFace V H) j i =
      ∑ x, ‖WilsonOpenCurvature.diff (unit n) V (maskedFace V H) j i j x‖^2 := by
    have hh : WilsonOpenCurvature.diff (unit n) V (maskedFace V H) j j i =
        -WilsonOpenCurvature.diff (unit n) V (maskedFace V H) j i j := by
      unfold WilsonOpenCurvature.diff
      rw [maskedFace_skew V H j i,add_comm]
      funext x
      simp only [WilsonOpenCurvature.deriv,WilsonOpenCurvature.bracket,Pi.neg_apply,mul_neg,
        neg_mul,neg_sub_neg,neg_sub]
    simp only [WilsonOpenCurvature.plane,WilsonOpenCurvature.energy,hh,Pi.neg_apply,norm_neg]
  rw [hs]
  refine (sum_le_sum (s := univ) (fun x _ => in_plane U V P H hk hd x i j)).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  rw [ht (fun x => loss k n U V P H x i j),ht (fun x => localPrice k n U V H d x i j)]
  simp only [localPrice,sum_ite_mem,univ_inter,sum_add_distrib,← mul_sum,front_swap V _ i j]
  linarith

theorem masked_gradient (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ 1) :
    (∑ i, ∑ j, WilsonOpenCurvature.plane (unit n) V (maskedFace V H) i j) ≤
      12*coefficient k*dissipation k n U V P H + 24*incidences k n U V H +
        24*stripFactor k*(faces V H 3+16*(overlap k*faces U P 3)) := by
  obtain ⟨d,hd,hcost⟩ := local_controls U P H hin hu
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => on_plane U V P H hk hd i j))
  have hn : (∑ _ : Axis, ∑ _ : Axis, ∑ x ∈ H, d x ^3) = 16 * ∑ x ∈ H, d x ^3 := by
    simp [Axis]; ring
  simp only [sum_add_distrib,← mul_sum,hn] at hs
  rw [sum_comm]
  unfold dissipation incidences faces
  simp only [sum_add_distrib]
  unfold faces at hcost
  linarith only [hs,mul_le_mul_of_nonneg_left hcost (strip_nn k)]

def variationFactor (k : ℕ) :=
  16*(12*coefficient k+24+24*stripFactor k*(1+64*overlap k))+32

theorem variationFactor_pos (k : ℕ) : 0 < variationFactor k := by
  have := coefficient_pos k
  have := strip_nn k
  unfold variationFactor overlap
  positivity

def fullVariation (V : Field (Box n) SU2) :=
  ∑ i, ∑ j, ∑ r, WilsonOpenCurvature.variation (unit n) V
    (WilsonOpenCurvature.face (unit n) V) i j r

private theorem gradient_price {v w D N G t c o : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ D)
    (hn : 0 ≤ N) (ht : 0 ≤ t) (hc : 0 ≤ c) (ho : 0 ≤ o)
    (hw : w ≤ v+4*D)
    (hg : G ≤ 16*(12*c*D+24*N+24*t*(v+16*(o*w)))+32*v) :
    G ≤ (16*(12*c+24+24*t*(1+64*o))+32)*(D+N+v) := by
  have hh : v+16*(o*w) ≤ (1+64*o)*(D+N+v) := by
    nlinarith only [hd,hn,mul_le_mul_of_nonneg_left hw ho, mul_nonneg ho hd,
      mul_nonneg ho hn, mul_nonneg ho hv]
  nlinarith only [hg,hv,hd,hn,mul_nonneg hc hn,mul_nonneg hc hv,
    mul_le_mul_of_nonneg_left hh ht]


/-- Control the actual open plaquettes, including differences transverse
to the face. The size of the output angles is unrestricted. -/
theorem gradient (hk : 1 ≤ k)
    (hu : ∀ y, ∀ i j, front U y i j ≤ 1) :
    fullVariation V ≤ variationFactor k *
      (dissipation k n U V univ univ + incidences k n U V univ + faces V univ 3) := by
  have hp := masked_gradient U V univ univ hk (fun _ _ => subset_univ _) (fun y _ => hu y)
  have he : maskedFace V univ = WilsonOpenCurvature.face (unit n) V := by
    funext i j x
    exact ite_eq_left (mem_univ x)
  rw [he] at hp
  have hh := WilsonOpenCurvature.all_directions (unit n) V
  have eq : ∑ i, ∑ j, WilsonOpenCurvature.cubic (WilsonOpenCurvature.face (unit n) V i j) =
      faces V univ 3 := by
    simp only [WilsonOpenCurvature.cubic,WilsonOpenCurvature.face,norm_square,faces,front]
  rw [eq] at hh
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => sum_cubic U V univ univ
      (show (0:ℝ) ≤ 1 by norm_num) (fun y _ => hu y) i j))
  simp only [sum_add_distrib,← mul_sum] at hc
  have hw : faces U univ 3 ≤ faces V univ 3 + 4*dissipation k n U V univ univ := by
    have hr : 8/area k ≤ 1 :=
      (div_le_iff₀ (area_pos _)).mpr (by linarith [area_large hk])
    have hn := mul_le_mul_of_nonneg_right hr (faces_nn V univ 3)
    unfold faces at hn ⊢
    unfold dissipation
    linarith only [hn,hc]
  exact gradient_price (faces_nn _ _ _) (dissipation_nn _ _ _ _)
    (incidences_nn _ _ _) (strip_nn k) (coefficient_pos k).le
    (by unfold overlap; positivity) hw (hh.trans (add_le_add
      (mul_le_mul_of_nonneg_left hp (by norm_num)) le_rfl))

/-- The corrected energy, the full gradient and a cubic reserve can
be paid simultaneously. Only the input needs a small chord bound. -/
theorem gradient_descent (hk : 1 ≤ k) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hs : 4*d*(correction k+neighborhoodFactor k) ≤ 1/4)
    (hu : ∀ y, ∀ i j, front U y i j ≤ d) :
    faces V univ 2 - correction k * faces V univ 3 +
        fullVariation V / (32 * variationFactor k) + (correction k/32)*faces V univ 3 ≤
      faces U univ 2 - correction k * faces U univ 3 +
        (localFactor k + 1/32) * incidences k n U V univ := by
  have hr := reserve U V univ univ hk (fun _ _ => subset_univ _) hd hd' hs (fun y _ => hu y)
  have hm := gradient U V hk (fun y i j => (hu y i j).trans hd')
  have hg : fullVariation V / (32 * variationFactor k) ≤
      (dissipation k n U V univ univ + incidences k n U V univ + faces V univ 3)/32 :=
    (div_le_iff₀ (mul_pos (by norm_num) (variationFactor_pos k))).mpr (by linarith only [hm])
  have ha : 1 ≤ correction k := by
    have h₀ : 4 ≤ localFactor k := by
      have := coefficient_pos k
      have := strip_nn k
      unfold localFactor
      linarith only [this,mul_nonneg (coefficient_pos k).le (sq_nonneg (stripFactor k)),
        coefficient_pos k]
    unfold correction
    linarith only [h₀,neighborhood_nn k]
  linarith only [hr,hg,dissipation_nn U V univ univ,
    mul_le_mul_of_nonneg_right ha (faces_nn V univ 3)]

/-- The nonnegative clipped energy controls the gradient even if the
output leaves the small-field chart. -/
theorem clipped_gradient (hk : 1 ≤ k)
    (hu : ∀ y, ∀ i j, front U y i j ≤ radius k) :
    energy k V univ + fullVariation V / (64 * (1+correction k) * variationFactor k) +
        (faces U univ 3 + faces V univ 3) / 2 ≤
      energy k U univ + (localFactor k + 1280) * incidences k n U V univ := by
  have hc := correction_pos k
  have hf := variationFactor_pos k
  have hh := gradient_descent U V hk (radius_pos k).le (limits k).1 (limits k).2.1 hu
  have he := descent U V hk (H := univ) (P := univ) (fun _ _ => subset_univ _) (fun y _ => hu y)
  rw [← energy_eq U univ (k := k) (fun y _ i j => (hu y i j).trans (limits k).2.2.1)] at hh
  have h₁ := (energy_sandwich V univ k).2
  have h₂ := mul_nonneg hc.le (faces_nn V univ 3)
  have h₃ := incidences_nn U V univ
  have h₄ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 + 2*correction k by positivity)
  have h₅ := mul_nonneg hc.le (faces_nn U univ 3)
  have h₆ : fullVariation V / (64 * (1+correction k) * variationFactor k) =
      (fullVariation V / (32*variationFactor k)) / (2*(1+correction k)) := by
    field_simp
    ring
  rw [h₆]
  have goal (a b c d : ℝ) (hd : 0 < d) (h : d*a+b+d*c ≤ d*(energy k U univ +
      (localFactor k + 1280) * incidences k n U V univ)) :
      a+b/d+c ≤ energy k U univ + (localFactor k+1280) * incidences k n U V univ := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    exact h
  apply goal _ _ _ _ (by positivity)
  linarith only [hh,h₁,h₂,h₃,h₄,h₅]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
