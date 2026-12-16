import Mettapedia.Combinatorics.WitnessRigidity.Diagonal

/-!
# An explicit inverse for a small signed table

Once an informative row has been found, the ratio of two responses
there gives their ratio everywhere. This recovers each bit, conditional
on the pivot coordinates and one further bit. The unnormalized mass
of that last bit then gives the full signed value.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

theorem SmallPivot.ratio_rule (p : SmallPivot f Y) (hs : S.card < Y.card)
    (hi : response f Y S i ≠ 0) (j : ι) (x : Finset ι) (hx : f x ≠ 0) :
    bit K j x = predict f Y j x + (response f Y S j / response f Y S i) *
      (bit K i x - predict f Y i x) := by
  have ha := weight_pos.mpr (active_of_response p.toPivot hs hi)
  by_cases hj : 0 < weight (residual f Y j)
  · have hc : ∃ t : K, ∀ z, residual f Y j z = t * residual f Y i z := by
      rcases p.residual_sign hj ha with h|h
      · exact ⟨1,fun z => by rw [h,one_mul]⟩
      · exact ⟨-1,fun z => by rw [h,neg_one_mul]⟩
    obtain ⟨t,ht⟩ := hc
    have hr : response f Y S j / response f Y S i = t := by
      apply (div_eq_iff hi).mpr
      rw [p.response_eq hs,p.response_eq hs,face,face,mul_sum]
      exact sum_congr rfl fun z _ => ht z
    rw [hr]
    apply mul_left_cancel₀ hx
    have := ht x
    unfold residual at this
    linear_combination this
  · have hr : response f Y S j = 0 := by
      by_contra hn
      exact hj (weight_pos.mpr (active_of_response p.toPivot hs hn))
    rw [hr,zero_div,zero_mul,add_zero]
    exact inactive_prediction hj hx

/-- An optional additional observation, with one multiplier per output. -/
abbrev Axis (ι K : Type*) := Option (ι × (ι → K))

def adjusted (u : ι → K) (r : Axis ι K) (x : Finset ι) (j : ι) : K :=
  match r with
  | none => u j
  | some (i,b) => u j + b j * (bit K i x - u i)

def matchesAxis (r : Axis ι K) (x z : Finset ι) : Prop :=
  match r with
  | none => True
  | some (i,_) => bit K i z = bit K i x

def fraction (u : ι → K) (r : Axis ι K) (x : Finset ι) : K :=
  match r with
  | none => 1
  | some (i,_) => if i ∈ x then u i else 1 - u i

omit [Fintype ι] [DecidableEq K] in
theorem adjusted_agree (u : ι → K) {r : Axis ι K} (h : matchesAxis r x z) :
    adjusted u r z = adjusted u r x := by
  rcases r with _|⟨i,b⟩
  · rfl
  · funext j
    simp only [adjusted,show bit K i z = bit K i x from h]

omit [Fintype ι] [DecidableEq K] in
theorem fraction_bit (r : Axis ι K) (x z : Finset ι) :
    fraction (fun j => bit K j z) r x ≠ 0 ↔ matchesAxis r x z := by
  rcases r with _|⟨i,b⟩
  · exact iff_of_true one_ne_zero trivial
  · by_cases hi : i ∈ x <;> by_cases he : i ∈ z <;>
      simp [fraction,matchesAxis,bit,hi,he]

theorem Pivot.fraction_sum (p : Pivot f Y) (hy : y ⊆ Y)
    (r : Axis ι K) (x : Finset ι) :
    (∑ z ∈ cell f Y y, f z * fraction (fun j => bit K j z) r x) =
      face f Y y * fraction (fun j => predict f Y j y) r x := by
  rcases r with _|⟨i,b⟩
  · simpa only [fraction,mul_one] using (face_eq_sum f Y y).symm
  · by_cases hi : i ∈ x
    · simpa only [fraction,ite_eq_left hi] using p.first_sum hy i
    · simp only [fraction,ite_eq_right hi,mul_sub,mul_one,sum_sub_distrib]
      rw [← face_eq_sum,p.first_sum hy]

omit [DecidableEq K] in
theorem Pivot.mass_eq (p : Pivot f Y) (hy : y ⊆ Y) :
    face f Y y = (-1:K)^y.card * face f Y ∅ := by
  have he : ((-1:K)^y.card)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul,neg_sq,one_pow,one_pow]
  rw [← p.lower.constant le_rfl hy,signed,← mul_assoc,← sq,he,one_mul]

end Mettapedia.Combinatorics.WitnessRigidity
