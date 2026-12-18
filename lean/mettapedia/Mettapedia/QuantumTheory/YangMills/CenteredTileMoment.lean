import Mettapedia.QuantumTheory.YangMills.CenteredTileBound
import Mettapedia.Combinatorics.PolymerGas.CoverBox
import Mathlib.Analysis.MeanInequalities

/-!
# Power estimates for translated plaquette tiles

On rectangular tori the centered translates of every fixed tile
offset partition the fine sites exactly, even if a period is one.
The sum of p-th powers through this kernel has factor b^(2p-4)
in four dimensions. For p below two this gives strict slack for
the nonlinear deviation of the Wilson block.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound

open CenteredConnectors CenteredWords SU2CenteredBlock
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas

def point (k : ℕ) (n : Axis → ℕ) (x : Box n) (z : Site) : Box (dilate k n) :=
  anchor k n x + fun i => (z i : ZMod (dilate k n i))

theorem connector_point (k : ℕ) (n : Axis → ℕ) (x : Box n) (p : Choice) :
    anchor k n x + lengthVec (unit (dilate k n)) (connector p) = point k n x p.1 := by
  ext i
  simp [connector_vector,point,unit,Finset.sum_apply]

variable {n : Axis → ℕ}
section Cells
variable [∀ i, NeZero (n i)]

private theorem low_digit (k m : ℕ) [NeZero m] (x : ZMod m) (z : ℤ) :
    ZMod.castHom (dvd_mul_right (2*k+1) m) (ZMod (2*k+1)) (scale (2*k+1) m x + z) = z := by
  have he (j : ℤ) : scale (2*k+1) m j =
      ((2*k+1 : ℕ) : ZMod ((2*k+1)*m)) * j := by simp [scale]
  have hx := he (x.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hx
  rw [hx,map_add,map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add]

theorem point_inj (k : ℕ) :
    Function.Injective (fun w : Box n × ↥(tile k) => point k n w.1 w.2) := by
  rintro ⟨x,⟨a,ha⟩⟩ ⟨y,⟨b,hb⟩⟩ h
  change point k n x a = point k n y b at h
  have he : a = b := by
    funext i
    have hh := congrArg (ZMod.castHom (dvd_mul_right (2*k+1) (n i)) (ZMod (2*k+1)))
      (congrFun h i)
    simp only [point,anchor,Pi.add_apply,low_digit] at hh
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
    have hu := mem_tile.mp ha i
    have hv := mem_tile.mp hb i
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
    omega
  subst b
  unfold point at h
  have hx := anchor_inj k n (add_right_cancel h)
  subst y
  rfl

theorem point_bij (k : ℕ) :
    Function.Bijective (fun w : Box n × ↥(tile k) => point k n w.1 w.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨point_inj k,?_⟩
  simp only [Fintype.card_prod,Fintype.card_coe,tile_card,Box,Fintype.card_pi,
    ZMod.card,dilate,prod_mul_distrib,prod_const,card_univ,Axis,Fintype.card_fin]
  rw [mul_comm]

theorem cells (k : ℕ) (f : Box (dilate k n) → ℝ) :
    ∑ x : Box n, ∑ z ∈ tile k, f (point k n x z) = ∑ y, f y := by
  have he := Equiv.sum_comp (Equiv.ofBijective _ (point_bij (n := n) k)) f
  rw [Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun x _ => ?_
  exact (Finset.sum_attach (tile k) (fun z => f (point k n x z))).symm

theorem translate_sum (k : ℕ) (f : Box (dilate k n) → ℝ) :
    ∑ x : Box n, 𝔼 p ∈ paths k,
      f (anchor k n x + lengthVec (unit (dilate k n)) (connector p)) =
      (∑ y, f y) / ((2*(k:ℝ)+1)^4) := by
  simp only [connector_point,paths,expect_product,expect_const univ_nonempty]
  simp only [expect_eq_sum_div_card,tile_card,←sum_div,cells]
  push_cast
  rfl

theorem tile_mass (k : ℕ) (u : Box (dilate k n) → ℝ) (a b : Letter) :
    ∑ x : Box n, tileSum (unit _) k u (anchor k n x) a b =
      (∑ y, u y) / ((2*(k:ℝ)+1)^2) := by
  let e := unit (dilate k n)
  have he (i j : ℕ) : ∑ x : Box n, 𝔼 p ∈ paths k,
      u (anchor k n x+lengthVec e (connector p)+i • delta e a+j • delta e b) =
      (∑ y, u y) / ((2*(k:ℝ)+1)^4) := by
    refine (translate_sum (n := n) k
      (fun y => u (y + i • delta e a + j • delta e b))).trans ?_
    have h := Equiv.sum_comp ((Equiv.addRight (i • delta e a)).trans
      (Equiv.addRight (j • delta e b))) u
    exact congrArg (fun z : ℝ => z / ((2*(k:ℝ)+1)^4)) h
  simp only [tileSum,expect_sum_comm]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Box n))) (t := range (2*k+1))]
  refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j) ?_
  simp only [sum_const,card_range,nsmul_eq_mul]
  push_cast
  field_simp

private theorem expected_pow {I : Type*} (s : Finset I) (hs : s.Nonempty)
    {f : I → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 i ∈ s, f i)^p ≤ 𝔼 i ∈ s, f i^p := by
  have hh : (0:ℝ) < #s := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [expect_eq_sum_div_card, Real.div_rpow (sum_nonneg hf) hh.le,
    expect_eq_sum_div_card, div_le_div_iff₀ (by positivity) hh]
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp hf) hh.le).trans_eq ?_
  rw [Real.rpow_sub_one hh.ne']
  field_simp

omit [∀ i, NeZero (n i)] in
theorem tile_nonneg (k : ℕ) {u : Box n → ℝ} (hu : ∀ y, 0 ≤ u y)
    (x : Box n) (a b : Letter) : 0 ≤ tileSum (unit _) k u x a b :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu _

theorem tile_moment (k : ℕ) (u : Box (dilate k n) → ℝ) (hu : ∀ y, 0 ≤ u y)
    (a b : Letter) {p : ℝ} (hp : 1 ≤ p) :
    ∑ x : Box n, (tileSum (unit _) k u (anchor k n x) a b)^p ≤
      (2*(k:ℝ)+1)^(2*p-4) * ∑ y, u y ^ p := by
  let c := (2*(k:ℝ)+1)^(p-1)
  have h (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∑ i ∈ range (2*k+1), f i)^p ≤ c * ∑ i ∈ range (2*k+1), f i ^ p := by
    simpa [c] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (range (2*k+1)) (f := f) hp (fun i _ => hf i)
  have he (x : Box n) : (tileSum (unit _) k u (anchor k n x) a b)^p ≤
      c * (c * tileSum (unit _) k (fun y => u y^p) (anchor k n x) a b) := by
    unfold tileSum
    refine (expected_pow _ (paths_available k)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu _) hp).trans ?_
    rw [mul_expect,mul_expect]
    refine expect_le_expect fun i _ =>
      (h _ (fun _ => sum_nonneg fun _ _ => hu _)).trans (mul_le_mul_of_nonneg_left ?_
        (by unfold c; positivity))
    rw [mul_sum]
    exact sum_le_sum fun j _ => h _ (fun _ => hu _)
  refine (sum_le_sum (fun x _ => he x)).trans_eq ?_
  rw [← mul_sum,← mul_sum,tile_mass]
  have hb : 0 < 2*(k:ℝ)+1 := by positivity
  unfold c
  rw [show 2*p-4 = (p-1)+(p-1)-(2:ℕ) by push_cast; ring,Real.rpow_sub hb _ (↑(2:ℕ)),
    Real.rpow_add hb,Real.rpow_natCast]
  ring

end Cells

open CoverBox (box)
open SU2WilsonCoordinates (quaternion_one norm_quaternion_sub_one_sq)

private theorem next (x : Box n) (i : Axis) :
    x + unit n i ∈ box 1 x ∧ x - unit n i ∈ box 1 x := by
  constructor
  · exact CoverBox.mem_box.mpr ⟨fun j => if j = i then 1 else 0,
      fun j => by by_cases h : j = i <;> simp [h], fun j => by simp [unit]⟩
  · exact CoverBox.mem_box.mpr ⟨fun j => if j = i then -1 else 0,
      fun j => by by_cases h : j = i <;> simp [h], fun j => by by_cases h : j = i <;> simp [unit,sub_eq_add_neg,h]⟩

private theorem walk (x : Box n) (w : Word) :
    x + lengthVec (unit n) w ∈ box w.length x := by
  induction w generalizing x with
  | nil => simp [lengthVec]
  | cons a w ih =>
    have hh : x + delta (unit n) a ∈ box 1 x := by
      rcases a with ⟨i,_|_⟩
      · exact (next _ _).1
      · simpa [delta,sub_eq_add_neg] using (next x i).2
    simpa [lengthVec,add_assoc,Nat.add_comm] using CoverBox.add hh (ih _)

theorem nearby {x y : Box n} {r : ℕ} (h : near (unit n) x r y) : y ∈ box r x := by
  obtain ⟨w,hw,rfl⟩ := h
  exact CoverBox.mono hw x (walk _ _)

/-- The last unit allows the base shift when a face is read backwards. -/
def patchRadius (k : ℕ) := 4*k+2*(2*k+1)+1

def front (U : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  curve (unit n) U x (i,false) (j,false)

theorem front_nn (U : Field (Box n) SU2) (x : Box n) (i j : Axis) : 0 ≤ front U x i j :=
  norm_nonneg _

theorem on_box (U : Field (Box n) SU2) (x : Box n) (k : ℕ) {d : ℝ}
    (hu : ∀ y ∈ box (patchRadius k) x, ∀ i j, front U y i j ≤ d) :
    localBound (unit n) x k U d := by
  rintro y hy i ⟨j,_|_⟩
  · exact hu y (CoverBox.mono (Nat.le_succ _) _ (nearby hy)) i j
  have he : curve (unit n) U y (i,false) (j,true) = front U (y-unit n j) i j := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [quaternion_one,norm_quaternion_sub_one_sq]
    have hb := face_back (unit n) U (y-unit n j) (j,false) (i,false)
    rw [face_swap _ _ _ (i,false) (WilsonPathDispersion.back _),face_swap _ _ _ (i,false) (j,false),
      WilsonBianchi.potential_inverse,WilsonBianchi.potential_inverse] at hb
    simpa [delta,WilsonPathDispersion.back] using congrArg (fun z : ℝ => 2*z) hb
  rw [he]
  exact hu _ (CoverBox.add (nearby hy) (next y j).2) i j

theorem rectangle_in (x : Box n) (k : ℕ) {p : Choice} (hp : p ∈ paths k)
    {i j : ℕ} (hi : i ∈ range (2*k+1)) (hj : j ∈ range (2*k+1)) (a b : Letter) :
    x+lengthVec (unit n) (connector p)+i • delta (unit n) a+j • delta (unit n) b ∈
      box (patchRadius k) x := by
  apply nearby
  refine ⟨connector p ++ List.replicate i a ++ List.replicate j b,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,patchRadius]
    have := length_connector hp
    simp only [mem_range] at hi hj
    omega
  · simp [lengthVec,add_assoc]

def excess (t u : ℝ) := max (u-t) 0

def clipped (U : Field (Box n) SU2) (t : ℝ) (P : Finset (Box n))
    (i j : Axis) (y : Box n) :=
  if y ∈ P then excess t (front U y i j) else 0

theorem clip_nn (U : Field (Box n) SU2) (t : ℝ) (P : Finset (Box n))
    (i j : Axis) (y : Box n) : 0 ≤ clipped U t P i j y := by
  unfold clipped excess
  split <;> simp

theorem clip_le (U : Field (Box n) SU2) (t : ℝ) {P : Finset (Box n)}
    (i j : Axis) {y : Box n} (hy : y ∈ P) : front U y i j ≤ t + clipped U t P i j y := by
  rw [clipped,ite_eq_left hy,excess]
  linarith [le_max_left (front U y i j-t) 0]

theorem tiles_local (k : ℕ) (U : Field (Box n) SU2) {P : Finset (Box n)} (x : Box n)
    (hp : box (patchRadius k) x ⊆ P) (i j : Axis) (t : ℝ) :
    tileSum (unit n) k (fun y => front U y i j) x (i,false) (j,false) ≤
      (2*(k:ℝ)+1)^2 * t + tileSum (unit n) k (clipped U t P i j) x (i,false) (j,false) := by
  let a := (i,false)
  let b := (j,false)
  have he : tileSum (unit n) k (fun _ => t) x a b = (2*(k:ℝ)+1)^2 * t := by
    simp only [tileSum,sum_const,card_range,nsmul_eq_mul,expect_const (paths_available k)]
    push_cast
    ring
  rw [← he]
  unfold tileSum
  rw [← expect_add_distrib]
  refine expect_le_expect fun p h => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun m hm => clip_le _ _ _ _ (hp (rectangle_in _ _ h hl hm _ _))

def patch (k : ℕ) (u : Axis → Axis → Box n → ℝ) (x : Box n) (p : ℝ) :=
  (∑ i, ∑ j, ∑ y ∈ box (patchRadius k) x, (u i j y)^p)^(1/p)

theorem patch_nn (k : ℕ) {u : Axis → Axis → Box n → ℝ} (hu : ∀ i j y, 0 ≤ u i j y)
    (x : Box n) (p : ℝ) : 0 ≤ patch k u x p :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Real.rpow_nonneg (hu _ _ _) _) _

theorem le_patch {k : ℕ} {u : Axis → Axis → Box n → ℝ} (hu : ∀ i j y, 0 ≤ u i j y)
    {x y : Box n} (hy : y ∈ box (patchRadius k) x) (i j : Axis) {p : ℝ} (hp : 0 < p) :
    u i j y ≤ patch k u x p := by
  have hn (a b : Axis) (z : Box n) : 0 ≤ u a b z ^p := Real.rpow_nonneg (hu _ _ _) _
  unfold patch
  refine le_trans (le_of_eq ?_ : u i j y ≤ (u i j y ^p)^(1/p))
    (Real.rpow_le_rpow (hn i j y) ?_ (by positivity))
  · rw [← Real.rpow_mul (hu _ _ _),mul_one_div_cancel hp.ne', Real.rpow_one]
  · exact (single_le_sum (f := fun z => u i j z ^ p) (fun z _ => hn _ _ _) hy).trans
      ((single_le_sum (f := fun b => ∑ y ∈ box (patchRadius k) x, u i b y^p)
        (fun _ _ => sum_nonneg fun _ _ => hn _ _ _) (mem_univ j)).trans
        (single_le_sum (f := fun a => ∑ b, ∑ y ∈ box (patchRadius k) x, u a b y^p)
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _ _) (mem_univ i)))

variable [∀ i, NeZero (n i)]

theorem congestion (r k : ℕ) (f : Box (dilate k n) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x : Box n, ∑ y ∈ box r (anchor k n x), f y) ≤
      ((2*(r:ℝ)+1)^4) * ∑ y, f y := by
  have he (x : Box n) : ∑ y ∈ box r (anchor k n x), f y =
      ∑ y, if y ∈ box r (anchor k n x) then f y else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf y)
  let S := univ.filter fun x => y ∈ box r (anchor k n x)
  have hc : S.card ≤ (2*r+1)^4 := by
    rw [← card_image_of_injective S (anchor_inj k n)]
    exact (card_le_card (show S.image (anchor k n) ⊆ box r y by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact CoverBox.symm (mem_filter.mp hx).2)).trans (CoverBox.card _ _)
  exact_mod_cast hc

theorem patch_cost (k : ℕ) {u : Axis → Axis → Box (dilate k n) → ℝ}
    (hu : ∀ i j y, 0 ≤ u i j y) {p : ℝ} (hp : 0 < p) :
    (∑ x : Box n, (patch k u (anchor k n x) p)^p) ≤
      (2*(patchRadius k:ℝ)+1)^4 * ∑ i, ∑ j, ∑ y, u i j y^p := by
  have hn (a b : Axis) (z : Box (dilate k n)) :
      0 ≤ u a b z ^p := Real.rpow_nonneg (hu _ _ _) _
  have he (x : Box n) : (patch k u (anchor k n x) p)^p =
      ∑ i, ∑ j, ∑ y ∈ box (patchRadius k) (anchor k n x), u i j y ^ p := by
    rw [patch, ← Real.rpow_mul (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => hn _ _ _),one_div_mul_cancel hp.ne',Real.rpow_one]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => congestion _ _ _ (hn i j)

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound
