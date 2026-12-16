import Mettapedia.Combinatorics.WitnessRigidity.Reconstruction
import Mettapedia.Combinatorics.WitnessRigidity.Seed

/-!
# A small set of rows suffices for the leading kernel

Use the m rows obtained by deleting one pivot coordinate. One more
row suffices in the nonminimum case. These rows span all the tests
in the sense that their common kernel agrees with the full kernel.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

variable {L : Finset (Finset ι)} {b : ι → K}

def rowKernel (f : Finset ι → K) (L : Finset (Finset ι)) (b : ι → K) : Prop :=
  ∀ S ∈ L, ∑ i, entry f S i * b i = 0

def basicRows (Y : Finset ι) : Finset (Finset ι) :=
  Y.image fun i => Y.erase i

structure Sufficient (f : Finset ι → K) (Y : Finset ι) (L : Finset (Finset ι)) : Prop where
  basic : basicRows Y ⊆ L
  size : ∀ S ∈ L, S.card + 1 = Y.card
  extra : (∀ i, ¬ 0 < weight (residual f Y i)) ∨
    ∃ S ∈ L, ∃ i, response f Y S i ≠ 0

omit [DecidableEq K] in
theorem rowKernel.gradient_sum (h : rowKernel f L b) (hb : basicRows Y ⊆ L) (j : ι) :
    ∑ i, gradient f Y i j * b i = 0 := by
  by_cases hj : j ∈ Y
  · have he := h (Y.erase j) (hb (mem_image_of_mem _ hj))
    simp only [gradient,ite_eq_left hj,div_eq_mul_inv]
    simp_rw [mul_right_comm _ (face f Y ∅)⁻¹ (b _)]
    rw [← sum_mul,he,zero_mul]
  · simp [gradient,hj]

omit [DecidableEq K] in
theorem rowKernel.predict_sum (h : rowKernel f L b) (hb : basicRows Y ⊆ L)
    (p : Pivot f Y) (x : Finset ι) :
    (∑ i, predict f Y i x * b i) = ∑ i, offset f Y i * b i := by
  simp_rw [p.predict_formula,add_mul,sum_mul]
  rw [sum_add_distrib,sum_comm (s := univ) (t := x)]
  simp [h.gradient_sum hb]

omit [DecidableEq K] in
theorem rowKernel.response_sum (h : rowKernel f L b) (hb : basicRows Y ⊆ L)
    (hs : S ∈ L) :
    ∑ i, response f Y S i * b i = 0 := by
  simp_rw [response,sub_mul,sum_mul,mul_assoc]
  rw [sum_sub_distrib,h _ hs,sub_zero,sum_comm (s := univ) (t := Y)]
  simp_rw [← mul_sum,h.gradient_sum hb,mul_zero]
  exact sum_const_zero

omit [DecidableEq K] in
theorem rowKernel.adjusted_sum (h : rowKernel f L b) (hb : basicRows Y ⊆ L)
    (hs : S ∈ L) (i : ι) (x : Finset ι) :
    ∑ j, adjusted (fun k => predict f Y k x)
      (some (i,fun k => response f Y S k / response f Y S i)) x j * b j =
      ∑ j, predict f Y j x * b j := by
  let c := (response f Y S i)⁻¹ * (bit K i x - predict f Y i x)
  have he (j) : response f Y S j / response f Y S i *
      (bit K i x - predict f Y i x) * b j = response f Y S j * b j * c := by
    unfold c
    rw [div_eq_mul_inv]; ring
  simp only [adjusted,add_mul,he,sum_add_distrib]
  rw [← sum_mul,h.response_sum hb hs,zero_mul,add_zero]

omit [DecidableEq K] in
theorem sum_bit_weight (x : Finset ι) (b : ι → K) :
    (∑ i ∈ x, b i) = ∑ i, bit K i x * b i := by
  rw [← sum_subset (subset_univ x) (f := fun i => bit K i x * b i)
    (by intros i _ hi; simp [bit,hi])]
  exact sum_congr rfl fun i hi => by simp [bit,hi]

theorem Sufficient.kernel_iff (c : Sufficient f Y L) (p : SmallPivot f Y) (b : ι → K) :
    rowKernel f L b ↔ kernel f Y.card b := by
  refine ⟨?_,fun h S hs => h _ (c.size S hs)⟩
  intro h
  apply ConstantOnHits.kernel _ p.lower
  refine ⟨∑ i, offset f Y i * b i,fun x hx => ?_⟩
  rw [sum_bit_weight,← h.predict_sum c.basic p.toPivot x]
  rcases c.extra with h₀|⟨S,hs,i,hi⟩
  · exact sum_congr rfl fun j _ => by rw [inactive_prediction (h₀ j) hx]
  · have hr := p.read_axis (show S.card < Y.card by have := c.size _ hs; omega) hi x hx
    exact (sum_congr rfl (fun j _ => congrArg (· * b j) (hr j))).trans
      (h.adjusted_sum c.basic hs i x)

theorem Sufficient.seed {f : Finset ι → F} (c : Sufficient (twist f) Y L)
    (p : SmallPivot (twist f) Y) (hf : Indicator f) (hz : f z ≠ 0) (x : Finset ι) :
    f x ≠ 0 ↔
      ∀ b, rowKernel (twist f) L b → (∑ i ∈ x, b i) = ∑ i ∈ z, b i := by
  have hn := (Nat.sub_add_cancel (card_le_univ Y)).symm
  have hd : DegreeLE f (Fintype.card ι - Y.card) :=
    degree_iff.mpr (p.lower.mono (by have := card_le_univ Y; omega))
  simp only [c.kernel_iff p, hf.seed hn hd (by rw [← weight_twist]; exact p.small) hz x]

end Mettapedia.Combinatorics.WitnessRigidity
