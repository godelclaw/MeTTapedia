import Mettapedia.Combinatorics.WitnessRigidity.Stability

/-!
# Support costs of tests on observed coordinates

A test vanishing on singletons costs one excess witness per nonzero
entry. A test requiring four distinct extensions costs three. The first
count forces two quadratic tests to meet on a double. The second count
rules out a cubic refinement of a quadratic test when both are nonzero.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

structure SmallPivot (f : Finset ι → K) (Y : Finset ι) : Prop extends Pivot f Y where
  small : 2 * weight f < 3 * 2^Y.card

/-- A function on cells that vanishes on all singletons and has order
at least the pivot order minus two. -/
structure CellTest (f : Finset ι → K) (Y : Finset ι) (g : Finset ι → K) : Prop where
  order : Vanishes g (Y.card - 2)
  outside : ∀ y, ¬ y ⊆ Y → g y = 0
  single : ∀ y ⊆ Y, (cell f Y y).card ≤ 1 → g y = 0

theorem CellTest.sub (hg : CellTest f Y g) (hh : CellTest f Y h) :
    CellTest f Y (fun y => g y - h y) :=
  ⟨hg.order.sub hh.order,fun y hy => by rw [hg.outside _ hy,hh.outside _ hy,sub_zero],
    fun y hy hc => by rw [hg.single _ hy hc,hh.single _ hy hc,sub_zero]⟩

theorem CellTest.neg (hg : CellTest f Y g) : CellTest f Y (fun y => -g y) := by
  have hn : Vanishes (fun _ : Finset ι => (0:K)) (Y.card-2) := by
    intro S _
    simp [face]
  have h₀ : CellTest f Y (fun _ => 0) := ⟨hn,fun _ _ => rfl,fun _ _ _ => rfl⟩
  simpa only [zero_sub] using h₀.sub hg

theorem CellTest.lower (hg : CellTest f Y g) (he : 0 < weight g) :
    2^Y.card ≤ 4 * weight g := by
  have h₀ := pow_pred Y.card
  have h₁ := pow_pred (Y.card - 1)
  rw [Nat.sub_sub,show (1:ℕ)+1=2 from rfl] at h₁
  have := hg.order.minimum he
  omega

theorem Pivot.cov_test (p : Pivot f Y) (i j : ι) : CellTest f Y (cov f Y i j) :=
  ⟨p.cov_order i j,fun _ hy => face_zero_outside _ hy,fun _ hy hc =>
    cov_zero_left (by rw [p.residual_empty hy i hc,card_empty]) _⟩

theorem SmallPivot.share (p : SmallPivot f Y) (hg : CellTest f Y g) (hh : CellTest f Y h)
    (lg : 0 < weight g) (lh : 0 < weight h) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 ∧ g y ≠ 0 ∧ h y ≠ 0 := by
  by_contra! hn
  have bound (z) (hz : z ∈ Y.powerset) :
      (if g z ≠ 0 then 1 else 0 : ℕ) + (if h z ≠ 0 then 1 else 0 : ℕ) + 1 ≤
        (cell f Y z).card := by
    have hu := mem_powerset.mp hz
    have hc := card_pos.mpr (p.nonempty hu)
    by_cases h₁ : (cell f Y z).card ≤ 1
    · simp [hg.single _ hu h₁,hh.single _ hu h₁]
      exact p.nonempty hu
    split_ifs with a b
    · have h₂ : (cell f Y z).card ≠ 2 := fun e => b (hn z hu e a)
      omega
    all_goals omega
  have hsum := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_cell_card,sum_const_nat (m := 1) (fun _ _ => rfl),
    card_powerset,sum_presence g Y hg.outside,sum_presence h Y hh.outside] at hsum
  have := hg.lower lg
  have := hh.lower lh
  have := p.small
  omega

/-- If a linear observable can be nonzero on the support of a quadratic
test only in cells of size at least four, it vanishes on that support. -/
theorem SmallPivot.refinement (p : SmallPivot f Y) (hg : CellTest f Y g)
    (hh : LinearForm h)
    (cost : ∀ y ⊆ Y, g y ≠ 0 → h y ≠ 0 → 4 ≤ (cell f Y y).card)
    (y) (he : g y ≠ 0) : h y = 0 := by
  by_contra hn
  let k := fun z => g z * h z
  have hk : 0 < weight k := weight_pos.mpr ⟨y,mul_ne_zero he hn⟩
  have bound (z) (hz : z ∈ Y.powerset) :
      (if g z ≠ 0 then 1 else 0 : ℕ) + 2 * (if k z ≠ 0 then 1 else 0 : ℕ) + 1 ≤
        (cell f Y z).card := by
    have hu := mem_powerset.mp hz
    have hc := card_pos.mpr (p.nonempty hu)
    by_cases h₀ : g z = 0
    · simpa [k,h₀] using hc
    have h₁ : ¬ (cell f Y z).card ≤ 1 := fun e => h₀ (hg.single _ hu e)
    by_cases h₂ : h z = 0
    · simp [k,h₀,h₂]; omega
    · simpa [k,h₀,h₂] using cost z hu h₀ h₂
  have hout (z) (h : ¬ z ⊆ Y) : k z = 0 := by simp [k,hg.outside _ h]
  have hsum := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_cell_card,
    sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,
    sum_presence g Y hg.outside,sum_presence k Y hout] at hsum
  have := hg.lower (weight_pos.mpr ⟨y,he⟩)
  have := p.small
  have : 2^(Y.card - 2 - 1) ≤ weight k := (hg.order.mul_linear hh).minimum hk
  have h₀ := pow_pred Y.card
  have h₁ := pow_pred (Y.card-1)
  have h₂ := pow_pred (Y.card-2)
  rw [Nat.sub_sub,show (1:ℕ)+1=2 from rfl] at h₁
  omega

/-- A linear constraint admitting at least one match per cell holds on
the entire support. It is enough to count, with no positivity assumption. -/
theorem SmallPivot.extend (p : SmallPivot f Y) (hg : LinearForm g)
    (hit : ∀ y ⊆ Y, ∃ x ∈ cell f Y y, g x = 0) :
    ∀ x, f x ≠ 0 → g x = 0 := by
  intro x hx
  by_contra hn
  let k := fun z => f z * g z
  have hk : 0 < weight k := weight_pos.mpr ⟨x,mul_ne_zero hx hn⟩
  have h (y) (hy : y ∈ Y.powerset) :
      (cell k Y y).card + 1 ≤ (cell f Y y).card := by
    obtain ⟨z,hz,he⟩ := hit y (mem_powerset.mp hy)
    apply card_lt_card
    constructor
    · intro u hu
      simp only [mem_cell,k,ne_eq,mul_eq_zero,not_or] at hu
      exact mem_cell.mpr ⟨hu.1.1,hu.2⟩
    · intro hc
      exact (mem_cell.mp (hc hz)).1 (by simp [k,he])
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_cell_card,sum_cell_card,
    sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset] at hs
  have := p.small
  have := pow_pred Y.card
  have : 2^(Y.card - 1) ≤ weight k := (p.lower.mul_linear hg).minimum hk
  omega

theorem SmallPivot.variance_pos (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) :
    0 < weight (cov f Y i i) := by
  by_contra hn
  have h (y) (hy : y ⊆ Y) :
      ∃ x ∈ cell f Y y, bit K i x - predict f Y i x = 0 := by
    have hc : ¬ (predict f Y i y ≠ 0 ∧ predict f Y i y ≠ 1) :=
      fun h => hn (weight_pos.mpr ⟨y,(p.cov_ne_iff hy i).mpr h⟩)
    push Not at hc
    by_contra! h
    have he (x) (hx : x ∈ cell f Y y) : bit K i x = 1 - predict f Y i y := by
      have hh := h x hx
      rw [predict_eq (mem_cell.mp hx).2] at hh
      by_cases h₀ : predict f Y i y = 0
      · rcases bit_eq_zero_or_one K i x with e|e <;> simp_all only [sub_zero,ne_eq,not_true_eq_false]
      · have h₁ := hc h₀
        rcases bit_eq_zero_or_one K i x with e|e <;> simp_all only [sub_self,ne_eq,not_true_eq_false]
    obtain ⟨x,hx⟩ := p.nonempty hy
    apply h x hx
    rw [predict_eq (mem_cell.mp hx).2]
    exact sub_eq_zero.mpr ((he x hx).trans (p.predict_of_constant hy i he).symm)
  have he := p.extend ((LinearForm.bit K i).sub (p.predict_linear i)) h
  obtain ⟨x,hx⟩ := weight_pos.mp hi
  exact hx (mul_eq_zero.mpr ((eq_or_ne (f x) 0).imp_right (he x)))

end Mettapedia.Combinatorics.WitnessRigidity
