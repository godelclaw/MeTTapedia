import Mettapedia.QuantumTheory.YangMills.CenteredTileMoment

/-!
# Propagation of excess curvature at an odd Wilson block

Use the positive part above a moving threshold. Keep the four noise
discrepancies separate from the curvature estimate. The incoming field
need only obey a fixed cutoff on the inverse patch. The comparison works
on subsets of the output and does not use a probability bound or an
expansion of the measure.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

namespace Excess

variable {I : Type*} {p : ℝ} {S : Finset I} {f g : I → ℝ}

/-- The counting norm for a nonnegative array. -/
def size (p : ℝ) (S : Finset I) (f : I → ℝ) := (∑ x ∈ S, f x ^ p) ^ (1/p)

theorem size_nn (hf : ∀ i, 0 ≤ f i) (p : ℝ) (S : Finset I) : 0 ≤ size p S f :=
  Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) _

theorem size_pow (hp : 0 < p) (S : Finset I) (hf : ∀ i, 0 ≤ f i) :
    size p S f ^ p = ∑ x ∈ S, f x ^ p := by
  rw [size,← Real.rpow_mul (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _),
    one_div_mul_cancel hp.ne',Real.rpow_one]

theorem mono (hp : 0 < p) (hf : ∀ i, 0 ≤ f i) (h : ∀ i ∈ S, f i ≤ g i) :
    size p S f ≤ size p S g := by
  exact Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _)
    (sum_le_sum fun i hi => Real.rpow_le_rpow (hf i) (h i hi) hp.le) (by positivity)

theorem triangle (hp : 1 ≤ p) (S : Finset I)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    size p S (fun i => f i + g i) ≤ size p S f + size p S g :=
  Real.Lp_add_le_of_nonneg S hp (fun i _ => hf i) (fun i _ => hg i)

theorem mul (hp : 0 < p) (S : Finset I) (hf : ∀ i, 0 ≤ f i) {c : ℝ} (hc : 0 ≤ c) :
    size p S (fun i => c * f i) = c * size p S f := by
  simp only [size, Real.mul_rpow hc (hf _),← mul_sum]
  rw [Real.mul_rpow (by positivity) (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _),
    ← Real.rpow_mul hc,mul_one_div_cancel hp.ne',Real.rpow_one]

theorem restrict {P : Finset I} (hp : 0 < p) (hf : ∀ i, 0 ≤ f i) (h : S ⊆ P) :
    size p S f ≤ size p P f :=
  Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _)
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Real.rpow_nonneg (hf i) _)) (by positivity)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def factor (k : ℕ) (p : ℝ) := (2*(k:ℝ)+1)^(2-4/p)
def multiplicity (k : ℕ) (p : ℝ) := (16 * (2*(patchRadius k:ℝ)+1)^4) ^ (1/p)

theorem tile_contraction (hp : 1 ≤ p) (H : Finset (Box n))
    {u : Box (dilate k n) → ℝ} (hu : ∀ y, 0 ≤ u y) (i j : Axis) :
    size p H (fun x => tileSum (unit _) k u (anchor k n x) (i,false) (j,false)) ≤
      factor k p * size p univ u := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hn := fun x : Box n => tile_nonneg k hu (anchor k n x) (i,false) (j,false)
  refine (restrict hp' hn (subset_univ H)).trans ?_
  unfold size factor
  refine (Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (hn x) _)
    (tile_moment _ _ hu _ _ hp) (by positivity : 0 ≤ 1/p)).trans_eq ?_
  have hb : 0 < 2*(k:ℝ)+1 := by positivity
  rw [Real.mul_rpow (by positivity) (sum_nonneg fun y _ => Real.rpow_nonneg (hu y) _),
    ← Real.rpow_mul hb.le,show (2*p-4)*(1/p) = 2-4/p by field_simp]

theorem multiplicity_bound (hp : 0 < p) (H : Finset (Box n))
    {u : Axis → Axis → Box (dilate k n) → ℝ} (hu : ∀ i j y, 0 ≤ u i j y)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i j, size p univ (u i j) ≤ A) :
    size p H (fun x => patch k u (anchor k n x) p) ≤ multiplicity k p * A := by
  have hn := fun x : Box n => patch_nn k hu (anchor k n x) p
  refine (restrict hp hn (subset_univ H)).trans ?_
  have hh : (∑ i, ∑ j, ∑ y, u i j y^p) ≤ 16 * A^p := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (size_pow hp univ (hu i j)).symm.le.trans (Real.rpow_le_rpow (size_nn (hu i j) p _)
        (hf i j) hp.le)) ?_
    simp only [sum_const,nsmul_eq_mul,card_univ,Axis,Fintype.card_fin]
    norm_num
    linarith
  unfold size multiplicity
  refine (Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (hn x) _)
    ((patch_cost k hu hp).trans (mul_le_mul_of_nonneg_left hh (by positivity)))
      (by positivity : 0 ≤ 1/p)).trans_eq ?_
  rw [← mul_assoc,mul_comm _ (16:ℝ),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha,mul_one_div_cancel hp.ne',Real.rpow_one]


def level (k : ℕ) (δ t w : ℝ) :=
  ((2*(k:ℝ)+1)^2 + err k 1 * δ)*t + 4*w

def loss (k : ℕ) (p δ : ℝ) := factor k p + err k 1 * δ * multiplicity k p

def above (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (w : ℝ) (i : Axis) (x : Box n) :=
  excess w (noise (rectangle k n) U V x i)

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

omit [∀ i, NeZero (n i)] in
theorem one {x : Box n} {P : Finset (Box (dilate k n))}
    (hin : box (patchRadius k) (anchor k n x) ⊆ P)
    {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ) (hp : 0 < p)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ δ)
    (w : ℝ) (i j : Axis) :
    excess (level k δ t w) (front V x i j) ≤
       tileSum (unit _) k (clipped U t P i j) (anchor k n x) (i,false) (j,false) +
       err k 1 * δ * patch k (clipped U t P) (anchor k n x) p +
       (above k n U V w i x + above k n U V w j (x+unit n i) +
        (above k n U V w j x + above k n U V w i (x+unit n j))) := by
  let m := patch k (clipped U t P) (anchor k n x) p
  let d := min δ (t+m)
  have hm : 0 ≤ m := patch_nn k (clip_nn _ _ _) _ _
  have hn : 0 ≤ d := le_min hd (by positivity)
  have hb : ∀ y ∈ box (patchRadius k) (anchor k n x), ∀ i j, front U y i j ≤ d := by
    intro y hy a b
    exact le_min (hu _ (hin hy) _ _) ((clip_le U t a b (hin hy)).trans
      (add_le_add le_rfl (le_patch (clip_nn _ _ _) hy _ _ hp)))
  have he : err k d ≤ err k 1 * δ * (t+m) := by
    have hh : d*d ≤ δ * (t+m) := mul_le_mul (min_le_left _ _) (min_le_right _ _) hn hd
    unfold err
    convert! mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 4 * (4*(k:ℝ)*(2*k+1))^2 by positivity) using 1 <;> ring
  have ha := CenteredTileBound.bound (rectangle k n) U V x i j hn (on_box U _ _ hb)
  have hl := tiles_local k U _ hin i j t
  have hs (y : Box n) (a : Axis) :
      noise (rectangle k n) U V y a ≤ w + above k n U V w a y := by
    unfold above excess
    linarith [le_max_left (noise (rectangle k n) U V y a - w) 0]
  have hv : 0 ≤ tileSum (unit _) k (clipped U t P i j) (anchor k n x) (i,false) (j,false) :=
    tile_nonneg _ (clip_nn _ _ _ _ _) _ _ _
  apply max_le
  · change front V x i j ≤ tileSum (unit _) k (fun y => front U y i j)
      (anchor k n x) (i,false) (j,false) + (noise (rectangle k n) U V x i +
      noise (rectangle k n) U V (x+unit n i) j +
      (noise (rectangle k n) U V x j + noise (rectangle k n) U V (x+unit n j) i)) + err k d at ha
    unfold level
    unfold m at he
    linarith only [ha,hl,he,hs x i,hs (x+unit n i) j,hs x j,hs (x+unit n j) i]
  · have hh := show 0 ≤ err k 1 by unfold err; positivity
    unfold above excess
    exact add_nonneg (add_nonneg hv (mul_nonneg (mul_nonneg hh hd) hm))
      (add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _)))

def rim (H : Finset (Box n)) :=
  H ∪ univ.biUnion fun i => H.image fun x => x+unit n i

omit [∀ i, NeZero (n i)] in
theorem shift (hp : 0 < p) (H : Finset (Box n)) {h : Box n → ℝ} (hh : ∀ i, 0 ≤ h i)
    (a : Axis) :
    size p H (fun x => h (x+unit n a)) ≤ size p (rim H) h := by
  refine le_trans (Eq.le ?_) (restrict hp hh
    (show H.image (fun x => x+unit n a) ⊆ rim H from fun x hx =>
      mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,mem_univ _,hx⟩))))
  rw [size,size,sum_image (fun _ _ _ _ h' => add_right_cancel h')]

omit [∀ i, NeZero (n i)] in
theorem four (hp : 1 ≤ p) (H : Finset (Box n)) {w N : ℝ}
    (hn : ∀ a, size p (rim H) (above k n U V w a) ≤ N) (i j : Axis) :
    size p H (fun x => above k n U V w i x + above k n U V w j (x+unit n i) +
        (above k n U V w j x + above k n U V w i (x+unit n j))) ≤ 4*N := by
  have he (a : Axis) (x : Box n) : 0 ≤ above k n U V w a x := le_max_right _ _
  have hp' := zero_lt_one.trans_le hp
  have ha (a b : Axis) : size p H (fun x =>
      above k n U V w a x + above k n U V w b (x+unit n a)) ≤ N+N :=
    (triangle hp H (he a) (fun x => he b (x+unit n a))).trans
      (add_le_add ((restrict hp' (he a) subset_union_left).trans (hn _))
        ((shift hp' H (he b) a).trans (hn _)))
  exact (triangle hp H (fun x => add_nonneg (he i x) (he j (x+unit n i)))
    (fun x => add_nonneg (he j x) (he i (x+unit n j)))).trans
      ((add_le_add (ha i j) (ha j i)).trans_eq (by ring))

theorem clip_size (t : ℝ) (P : Finset (Box n)) (i j : Axis) (hp : 0 < p) :
    size p univ (clipped V t P i j) = size p P (fun x => excess t (front V x i j)) := by
  rw [size,size]
  congr 1
  rw [← sum_subset (subset_univ P) (f := fun x => clipped V t P i j x ^ p)
    (fun x _ hx => by simp [clipped,hx,Real.zero_rpow hp.ne'])]
  exact sum_congr rfl fun x hx => by simp [clipped,hx]

/-- Plane-by-plane bound. The constants hold simultaneously on every
output set H. P only needs to contain the inverse neighborhoods of H. -/
theorem step (hp : 1 ≤ p) {H : Finset (Box n)} {P : Finset (Box (dilate k n))}
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    {t δ w A N : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ δ)
    (ha : 0 ≤ A) (hf : ∀ i j, size p P (fun y => excess t (front U y i j)) ≤ A)
    (hn : ∀ a, size p (rim H) (above k n U V w a) ≤ N) (i j : Axis) :
    size p H (fun x => excess (level k δ t w) (front V x i j)) ≤ loss k p δ*A + 4*N := by
  have hp' := zero_lt_one.trans_le hp
  have hc : 0 ≤ err k 1 * δ := by unfold err; positivity
  have hs (i j : Axis) : size p univ (clipped U t P i j) ≤ A :=
    (clip_size U t P i j hp').le.trans (hf _ _)
  have he (a : Axis) (x : Box n) : 0 ≤ above k n U V w a x := le_max_right _ _
  have hy (x : Box n) := tile_nonneg k (clip_nn U t P i j) (anchor k n x) (i,false) (j,false)
  have hz (x : Box n) := patch_nn k (clip_nn U t P) (anchor k n x) p
  refine (mono hp' (fun x => le_max_right _ _) (fun x hx =>
    one U V (hin x hx) ht hd hp' hu w i j)).trans ?_
  refine (triangle hp H (fun x => add_nonneg (hy x) (mul_nonneg hc (hz x)))
    (fun x => add_nonneg (add_nonneg (he i x) (he j (x+unit n i)))
      (add_nonneg (he j x) (he i (x+unit n j))))).trans
      (add_le_add ?_ (four U V hp H hn i j))
  refine (triangle hp H hy (fun x => mul_nonneg hc (hz x))).trans ?_
  rw [mul hp' H hz hc,loss,add_mul,mul_assoc (err k 1 * δ)]
  exact add_le_add ((tile_contraction hp H (clip_nn _ _ _ i j) _ _).trans
    (mul_le_mul_of_nonneg_left (hs i j) (by unfold factor; positivity)))
    (mul_le_mul_of_nonneg_left (multiplicity_bound hp' H (clip_nn _ _ _) ha hs) hc)

theorem factor_lt (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2) : factor k p < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · rw [sub_neg,lt_div_iff₀ hp]
    linarith

def cutoff (k : ℕ) (p : ℝ) :=
  (1-factor k p)/(2*(1+err k 1 * multiplicity k p))

theorem cutoff_pos (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2) : 0 < cutoff k p := by
  have hh := sub_pos.mpr (factor_lt hk hp hp')
  unfold cutoff multiplicity err at *
  positivity

theorem contraction (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2) {δ : ℝ} (hd : δ ≤ cutoff k p) :
    loss k p δ ≤ (1+factor k p)/2 ∧ (1+factor k p)/2 < 1 := by
  have hh := factor_lt hk hp hp'
  have hn : 0 ≤ err k 1 * multiplicity k p := by unfold err multiplicity; positivity
  have he := (le_div_iff₀ (by positivity : 0 < 2*(1+err k 1 * multiplicity k p))).mp hd
  refine ⟨?_,by linarith⟩
  unfold loss
  by_cases hs : 0 ≤ δ
  · linarith
  · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hn]

theorem level_nonneg {δ t w : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    0 ≤ level k δ t w := by unfold level err; positivity

theorem level_mono {δ t w a : ℝ} (hd : 0 ≤ δ) (ht : t ≤ a) :
    level k δ t w ≤ level k δ a w := by
  unfold level err
  gcongr

omit [∀ i, NeZero (n i)] in
/-- A deterministic propagation bound with no moment assumptions. -/
theorem hard {H : Finset (Box n)} {P : Finset (Box (dilate k n))}
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    {t δ w : ℝ} (ht : 0 ≤ t) (hd : t ≤ δ)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ t)
    (hn : ∀ x ∈ rim H, ∀ i, noise (rectangle k n) U V x i ≤ w)
    (x : Box n) (hx : x ∈ H) (i j : Axis) :
    front V x i j ≤ level k δ t w := by
  have hh a b y : clipped U t P a b y = 0 := by
    by_cases h : y ∈ P
    · simp [clipped,h,excess,max_eq_right (sub_nonpos.mpr (hu _ h a b))]
    · simp [clipped,h]
  have hz (y) (hy : y ∈ rim H) (a) : above k n U V w a y = 0 :=
    max_eq_right (sub_nonpos.mpr (hn _ hy _))
  have he (a) : x+unit n a ∈ rim H :=
    mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,mem_univ _,mem_image_of_mem _ hx⟩))
  have hl := one U V (hin x hx) ht (ht.trans hd) (by norm_num : (0:ℝ) < 1)
    (fun y hy a b => (hu y hy a b).trans hd) w i j
  have hx' : x ∈ rim H := mem_union.mpr (.inl hx)
  simp only [tileSum,patch,hh,hz x hx',hz _ (he i),hz _ (he j),one_div,inv_one,Real.rpow_one,
    sum_const_zero,expect_const_zero,mul_zero,add_zero] at hl
  exact sub_nonpos.mp ((le_max_left _ _).trans hl)

end Excess
end Mettapedia.QuantumTheory.YangMills.CenteredTileBound
