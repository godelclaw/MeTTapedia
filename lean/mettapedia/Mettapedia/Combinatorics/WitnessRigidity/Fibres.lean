import Mettapedia.Combinatorics.WitnessRigidity.RankOne

/-!
# A single hidden bit suffices

For a thin ternary table, choose any coordinate that varies within a
cell. Its value distinguishes the witnesses in *every* cell. The affine
predictor of that coordinate locates the doubles exactly. The other
predictors are either literals, or agree with it up to complementation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}

def deviation (f : Finset ι → F) (Y : Finset ι) (i : ι) (x : Finset ι) : F :=
  bit F i x - predict f Y i x

abbrev Varies (f : Finset ι → F) (Y : Finset ι) (i : ι) := Live f (deviation f Y i)

theorem Pivot.centered_bit (p : Pivot f Y) (i : ι) : Centered f Y (deviation f Y i) :=
  ⟨(LinearForm.bit F i).sub (p.predict_linear i), fun _ hy => p.centered hy i⟩

theorem varies_iff : Varies f Y i ↔ 0 < weight (residual f Y i) := by
  simp only [Varies, Live, weight_pos, residual, deviation, ne_eq, mul_eq_zero, not_or]

theorem fixed_prediction (h : ¬ Varies f Y i) (hx : x ∈ cell f Y y) :
    bit F i x = predict f Y i y := by
  have he := not_live h (mem_cell.mp hx).1
  unfold deviation at he
  rw [predict_eq (mem_cell.mp hx).2] at he
  exact sub_eq_zero.mp he

theorem Pivot.fixed_literal (p : Pivot f Y) (h : ¬ Varies f Y i) :
    ∃ (r : Option ι) (b : Bool), (∀ j, r = some j → j ∈ Y) ∧
      ∀ y ⊆ Y, ∀ x ∈ cell f Y y, flip b (bit F i x) = read r y := by
  have good (y) (hy : y ⊆ Y) : predict f Y i y ≠ 2 := by
    obtain ⟨x,hx⟩ := p.nonempty hy
    rw [← fixed_prediction h hx, is_bit]
    exact bit_eq_zero_or_one F i x
  obtain ⟨r,b,hr,hb⟩ := (p.predict_linear i).literal good
  refine ⟨r,b,hr,?_⟩
  intro y hy x hx
  rw [fixed_prediction h hx, hb y hy]

theorem Pivot.varies_outside (p : Pivot f Y) (h : Varies f Y i) : i ∉ Y := by
  intro hi
  obtain ⟨x,hx,he⟩ := h
  apply he
  apply sub_eq_zero.mpr
  rw [predict_eq (show x ∩ Y = x ∩ Y from rfl)]
  symm
  apply p.predict_of_constant inter_subset_right
  intro z hz
  have eq := congrArg (fun t => i ∈ t) (mem_cell.mp hz).2
  simp only [mem_inter, hi, and_true] at eq
  simp [bit,eq]

theorem Pivot.fibre_injective (p : Pivot f Y) (t : Thin f Y) (h : Varies f Y i)
    (hx : x ∈ cell f Y y) (hz : z ∈ cell f Y y) (he : bit F i x = bit F i z) : x = z := by
  have eq : deviation f Y i x = deviation f Y i z := by
    unfold deviation
    rw [he, predict_eq (mem_cell.mp hx).2, predict_eq (mem_cell.mp hz).2]
  apply ext_bit (K := F)
  intro j
  by_cases hj : Varies f Y j
  · have e : deviation f Y j x = deviation f Y j z := by
      rcases p.rank_one t (p.centered_bit j) (p.centered_bit i) hj h with a|a <;>
        rw [a _ (mem_cell.mp hx).1, a _ (mem_cell.mp hz).1, eq]
    unfold deviation at e
    rw [predict_eq (mem_cell.mp hx).2, predict_eq (mem_cell.mp hz).2] at e
    exact sub_left_inj.mp e
  · rw [fixed_prediction hj hx, fixed_prediction hj hz]

theorem Pivot.one_bit (p : Pivot f Y) (t : Thin f Y) (y : Finset ι) :
    (cell f Y y).card ≤ 2 := by
  by_cases h : 1 < (cell f Y y).card
  · obtain ⟨i,hi⟩ := exists_active h
    have hv : Varies f Y i := by
      obtain ⟨x,hx⟩ := card_pos.mp hi
      exact varies_iff.mpr (weight_pos.mpr ⟨x,(mem_cell.mp hx).1⟩)
    have hb : (cell f Y y).card ≤ ({0,1} : Finset F).card := by
      apply card_le_card_of_injOn (bit F i)
      · intro x _
        simpa only [Finset.mem_coe, mem_insert, mem_singleton] using bit_eq_zero_or_one F i x
      · exact fun _ hx _ hz he => p.fibre_injective t hv hx hz he
    simpa using hb
  · omega

theorem Pivot.predict_double (p : Pivot f Y) (t : Thin f Y) (h : Varies f Y i)
    (hy : y ⊆ Y) (hc : (cell f Y y).card = 2) : predict f Y i y = 2 := by
  obtain ⟨x,z,ne,e⟩ := card_eq_two.mp hc
  have hx : x ∈ cell f Y y := by simp [e]
  have hz : z ∈ cell f Y y := by simp [e]
  have hb : bit F i x ≠ bit F i z := fun he => ne (p.fibre_injective t h hx hz he)
  have he := (p.centered_bit i).double p hy e ne
  unfold deviation at he
  rw [predict_eq (mem_cell.mp hz).2, predict_eq (mem_cell.mp hx).2] at he
  have key : ∀ a b c : F, (a=0 ∨ a=1) → (b=0 ∨ b=1) → a ≠ b → b-c = -(a-c) → c=2 := by
    decide
  exact key _ _ _ (bit_eq_zero_or_one F i x) (bit_eq_zero_or_one F i z) hb he

theorem Pivot.predict_single (p : Pivot f Y) (i : ι) (hy : y ⊆ Y)
    (hc : (cell f Y y).card = 1) (hx : x ∈ cell f Y y) : bit F i x = predict f Y i y :=
  (p.predict_of_constant hy i (fun _ hz => by rw [card_le_one_iff.mp hc.le hz hx])).symm

theorem Pivot.cell_formula (p : Pivot f Y) (t : Thin f Y) (h : Varies f Y i) (hy : y ⊆ Y) :
    (cell f Y y).card = 1 + miss (predict f Y i y) := by
  have h₀ := card_pos.mpr (p.nonempty hy)
  have h₁ := p.one_bit t y
  rcases (show (cell f Y y).card = 1 ∨ (cell f Y y).card = 2 by omega) with e|e
  · obtain ⟨x,hx⟩ := p.nonempty hy
    have hn : predict f Y i y ≠ 2 := (is_bit _).mpr
      (by rw [← p.predict_single i hy e hx]; exact bit_eq_zero_or_one F i x)
    simp [miss,hn,e]
  · simp [miss,p.predict_double t h hy e,e]

theorem Pivot.excess (p : Pivot f Y) (t : Thin f Y) (h : Varies f Y i) :
    weight f = 2^Y.card + misses Y (predict f Y i) := by
  rw [← sum_cell_card f Y, sum_congr rfl (fun y hy => p.cell_formula t h (mem_powerset.mp hy)),
    sum_add_distrib, sum_const_nat (m := 1) (fun _ _ => rfl), card_powerset, mul_one]
  rfl

theorem Pivot.align (p : Pivot f Y) (t : Thin f Y) (hi : Varies f Y i) (hj : Varies f Y j) :
    (∀ y ⊆ Y, predict f Y i y = predict f Y j y) ∨
    (∀ y ⊆ Y, predict f Y i y = 1 - predict f Y j y) := by
  let E := fun y => miss (predict f Y i y)
  have eq {j : ι} (h : Varies f Y j) : misses Y (predict f Y j) = ∑ y ∈ Y.powerset, E y := by
    change misses Y (predict f Y j) = misses Y (predict f Y i)
    exact Nat.add_left_cancel ((p.excess t h).symm.trans (p.excess t hi))
  have fits {j : ι} (h : Varies f Y j) : Fits Y E (predict f Y j) := by
    refine ⟨p.predict_linear j, ?_, ?_⟩
    · intro y hy
      unfold E
      have := p.cell_formula t hi hy
      have := p.cell_formula t h hy
      omega
    · have h₀ := p.residual_bound j
      have h₁ := varies_iff.mp h
      have h₂ := p.gap
      have := p.excess t h
      omega
  apply (fits hi).align_equal (fits hj) _ (eq hi) (eq hj)
  rw [← eq hi]
  have := p.excess t hi
  unfold Thin at t
  omega

end Mettapedia.Combinatorics.WitnessRigidity
