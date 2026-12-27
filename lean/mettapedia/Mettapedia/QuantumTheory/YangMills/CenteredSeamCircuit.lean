import Mettapedia.QuantumTheory.YangMills.CenteredTileBound
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The cost of the ordered product around a copied seam

In a plane where the only nonidentity links cross the middle cuts,
each concentric square sees the same coarse plaquette. A comparison
with any pure gauge pays its squared chord divided by the perimeter.
The disjoint squares give a logarithm.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam

open CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)

variable {r l h : ℕ}

theorem line (f : ℕ → SU2) (u : SU2) (hl : l ≤ r) (hh : r < h)
    (hh' : h ≤ 2*r+1) :
    gap (f l) (u*f h)^2 ≤ ((h-l:ℕ):ℝ) *
      ∑ i ∈ range (2*r+1), gap (f i) ((if i = r then u else 1)*f (i+1))^2 := by
  let g (i : ℕ) := if i ≤ r then f i else u*f i
  have hp := dist_le_Ico_sum_dist (fun i => quaternion (g i)) (hl.trans hh.le)
  simp only [dist_eq_norm] at hp
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Ico l h) (f := fun i => gap (g i) (g (i+1))))
  rw [Nat.card_Ico,show g l = f l from ite_eq_left hl,
    show g h = u * f h from ite_eq_right (not_le.mpr hh)] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs : Ico l h ⊆ range (2*r+1) :=
    fun i hi => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hh')
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun i _ => le_of_eq ?_
  rcases lt_trichotomy i r with h|rfl|h
  · simp [g,h.le,h.ne,h]
  · simp [g]
  · simp [g,not_le.mpr h,h.ne',left,show ¬i+1 ≤ r by omega]

private theorem meet (a b c d x y z w : SU2) :
    gap (a*b) (c*d) ≤ gap x (a*y) + gap y (b*w) + (gap x (c*z) + gap z (d*w)) := by
  rw [← right _ _ w,mul_assoc,mul_assoc]
  refine (triangle _ x _).trans (add_le_add ?_ ?_)
  · rw [symm]
    exact (triangle _ (a*y) _).trans (add_le_add le_rfl (left ..).le)
  · exact (triangle _ (c*z) _).trans (add_le_add le_rfl (left ..).le)

private theorem cauchy {x y z w u n A B C D : ℝ} (hu : 0 ≤ u) (hn : 0 < n)
    (h : u ≤ x+y+(z+w)) (ha : x^2 ≤ n*A) (hb : y^2 ≤ n*B)
    (hc : z^2 ≤ n*C) (hd : w^2 ≤ n*D) :
    (1/(4*n))*u^2 ≤ (A+D)+(C+B) := by
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 4*n)]
  nlinarith only [pow_le_pow_left₀ hu h 2,ha,hb,hc,hd,sq_nonneg (x-y),
    sq_nonneg (z-w),sq_nonneg ((x+y)-(z+w))]

def row (r : ℕ) (g : ℕ → ℕ → SU2) (a d : SU2) (j : ℕ) :=
  ∑ i ∈ range (2*r+1),
    gap (g i j) ((if i = r then (if j ≤ r then a else d) else 1) * g (i+1) j)^2

theorem shell (g : ℕ → ℕ → SU2) (a b c d : SU2) (hl : l ≤ r) (hh : r < h)
    (hh' : h ≤ 2*r+1) :
    (1/(4*((h-l:ℕ):ℝ)))*gap (a*b) (c*d)^2 ≤
      (row r g a d l + row r g a d h) +
      (row r (flip g) c b l + row r (flip g) c b h) := by
  have hn : 0 < ((h-l:ℕ):ℝ) := by exact_mod_cast (show 0 < h-l by omega)
  apply cauchy (show 0 ≤ gap (a*b) (c*d) from norm_nonneg _) hn
    (meet a b c d (g l l) (g h l) (g l h) (g h h))
  · simpa only [row,ite_eq_left hl] using line (fun i => g i l) a hl hh hh'
  · simpa only [row,flip,ite_eq_right (not_le.mpr hh)] using line (g h) b hl hh hh'
  · simpa only [row,flip,ite_eq_left hl] using line (g l) c hl hh hh'
  · simpa only [row,ite_eq_right (not_le.mpr hh)] using line (fun i => g i h) d hl hh hh'

private theorem shells_disjoint (r : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range r, (f (r-i) + f (r+i+1)) ≤ ∑ j ∈ range (2*r+1), f j := by
  let s := (range r).image (fun i => r-i)
  let t := (range r).image (fun i => r+i+1)
  have he : s ∪ t ⊆ range (2*r+1) := by
    intro x hx
    simp only [s,t,mem_union,mem_image,mem_range] at hx ⊢
    rcases hx with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩ <;> omega
  have hd : Disjoint s t := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    omega
  rw [sum_add_distrib]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => hf i))
  rw [sum_union hd]
  apply congrArg₂ (· + ·)
  · symm
    apply sum_image
    intro i hi j hj hij
    simp only [Finset.mem_coe,mem_range] at hi hj
    change r-i = r-j at hij
    omega
  · symm
    apply sum_image
    intro i _ j _ hij
    change r+i+1 = r+j+1 at hij
    omega

def price (r : ℕ) := ∑ i ∈ range r, 1/(4*(2*(i:ℝ)+1))

theorem log_price (r : ℕ) : Real.log ((r:ℝ)+1)/8 ≤ price r := by
  have h := log_add_one_le_harmonic r
  simp only [harmonic,Nat.cast_add,Nat.cast_one,Rat.cast_sum,Rat.cast_inv] at h
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  push_cast
  rw [← one_div,div_div]
  gcongr 1 / ?_
  linarith

theorem plane (r : ℕ) (g : ℕ → ℕ → SU2) (a b c d : SU2) :
    price r * gap (a*b) (c*d)^2 ≤
      (∑ j ∈ range (2*r+1), row r g a d j) +
      (∑ j ∈ range (2*r+1), row r (flip g) c b j) := by
  have he (f : ℕ → ℕ → SU2) (u v : SU2) :=
    shells_disjoint r (row r f u v) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [price,sum_mul]
  refine le_trans ?_ (add_le_add (he g a d) (he (flip g) c b))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have h := shell g a b c d (show r-i ≤ r by omega)
    (show r < r+i+1 by omega) (by omega)
  rw [show r+i+1-(r-i) = 2*i+1 by omega] at h
  push_cast at h
  exact h

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam
