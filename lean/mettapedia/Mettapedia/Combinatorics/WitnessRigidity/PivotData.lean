import Mettapedia.Combinatorics.WitnessRigidity.TopLayer

/-!
# Reading affine predictions from neighbouring coefficients

A pivot is one nonzero entry of the leading layer. Replacing a single
coordinate gives all slopes. Adding one coordinate reads the affine
offset from the next layer. To measure a residual on a derivative row,
only the leading layer is needed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

def gradient (f : Finset ι → K) (Y : Finset ι) (i j : ι) : K :=
  if j ∈ Y then entry f (Y.erase j) i / face f Y ∅ else 0

def offset (f : Finset ι → K) (Y : Finset ι) (i : ι) : K :=
  1 - entry f Y i / face f Y ∅

def response (f : Finset ι → K) (Y S : Finset ι) (i : ι) : K :=
  (∑ j ∈ Y, entry f S j * gradient f Y i j) - entry f S i

omit [DecidableEq K] in
theorem Pivot.predict_formula (p : Pivot f Y) (i : ι) (x : Finset ι) :
    predict f Y i x = offset f Y i + ∑ j ∈ x, gradient f Y i j := by
  let g (z) := f z * bit K i z
  have he (j) (hj : j ∈ x ∩ Y) : face g (Y.erase j) ∅ = -entry f (Y.erase j) i := by
    unfold g
    rw [face_mul_bit,p.lower _ (card_erase_lt_of_mem (mem_inter.mp hj).2),
      zero_sub]
  unfold predict offset gradient
  rw [(p.lower.mul_bit i).affine (by omega) inter_subset_right, face_mul_bit,
    sum_congr rfl he, sum_neg_distrib, sub_neg_eq_add, add_div, sub_div, div_self p.detects,
    sum_ite_mem x Y (fun j => entry f (Y.erase j) i / face f Y ∅)]
  simp only [div_eq_mul_inv,sum_mul]

omit [DecidableEq K] in
theorem Pivot.response_eq (p : Pivot f Y) (hs : S.card < Y.card) (i : ι) :
    response f Y S i = face (residual f Y i) S ∅ := by
  have he : face (residual f Y i) S ∅ = face (fun x => f x * bit K i x) S ∅ -
      face (fun x => f x * (offset f Y i + ∑ j ∈ x, gradient f Y i j)) S ∅ := by
    unfold residual face
    simp_rw [p.predict_formula,mul_sub,sum_sub_distrib]
  rw [he,face_mul_bit,p.lower _ hs,p.lower.contract hs, response,
    ← sum_subset (subset_univ Y) (f := fun j => entry f S j * gradient f Y i j)
      (by intros j _ hj; simp [gradient,hj])]
  ring

omit [DecidableEq K] in
theorem Pivot.gradient_self (p : Pivot f Y) (hi : i ∈ Y) (j : ι) :
    gradient f Y i j = if j = i then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    rw [gradient, ite_eq_left hi, entry, insert_erase hi, div_self p.detects,ite_eq_left rfl]
  rw [gradient, ite_eq_right hj]
  split
  · rename_i h
    rw [entry_of_mem p.lower (card_erase_lt_of_mem h) (mem_erase.mpr ⟨Ne.symm hj,hi⟩),
      zero_div]
  · rfl

end Mettapedia.Combinatorics.WitnessRigidity
