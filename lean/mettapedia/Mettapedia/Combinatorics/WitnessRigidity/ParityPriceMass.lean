import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceSix

/-!
# The board and both orientations have the same upper budget

At each row at most six columns have distance five. The disagreement
set determines the column, so the argument needs only an injection.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

abbrev Cell := Word × Word
abbrev board := words true ×ˢ words false

def wt (z : Cell) : ℕ := 4 + if (six.directions z).card = 5 then 1 else 0

theorem invariant (i : D) (x : Cell) : wt (reflect six i x) = wt x := by
  simp [wt,six.unchanged]

theorem symmetric (x y : Word) : wt (x,y) = wt (y,x) := by
  have e : six.directions (x,y) = six.directions (y,x) := by
    ext j
    rw [Cube.mem,Cube.mem]
    exact ne_comm
  rw [wt,wt,e]

theorem row (x : Word) (p : Bool) : (∑ y ∈ words p, wt (x,y)) ≤ 134 := by
  let f := fun y => six.directions (x,y)
  have bound : ((words p).filter fun y => (f y).card = 5).card ≤
      ((univ : Finset D).powersetCard 5).card := by
    refine card_le_card_of_injOn f (fun y hy =>
      mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hy).2⟩) ?_
    intro y _ z _ e
    ext i
    have q : x i ≠ y i ↔ x i ≠ z i :=
      (six.mem i (x,y)).symm.trans ((show i ∈ f y ↔ i ∈ f z by rw [e]).trans (six.mem i (x,z)))
    cases h₁ : x i <;> cases h₂ : y i <;> cases h₃ : z i <;> simp_all
  rw [card_powersetCard,card_univ,show Fintype.card D = 6 by rfl,
    show Nat.choose 6 5 = 6 by decide] at bound
  unfold wt
  rw [sum_add_distrib,sum_const,cardinal,smul_eq_mul,sum_boole]
  exact Nat.add_le_add_left bound 128

structure Rates (w : Cell → ℕ) (n : ℕ) : Prop where
  swap : ∀ x y, w (x,y) = w (y,x)
  max : ∀ x p, (∑ y ∈ words p, w (x,y)) ≤ n
  reflect_eq : ∀ i x, w (reflect six i x) = w x

def unit : Cell → ℕ := fun _ => 1

theorem rates : Rates wt 134 := ⟨symmetric,row,invariant⟩
theorem flat : Rates unit 32 := ⟨fun _ _ => rfl,by simp [unit,cardinal],fun _ _ => rfl⟩

variable {w : Cell → ℕ} {n : ℕ}

theorem Rates.global_bound (h : Rates w n) : ∑ z ∈ board, w z ≤ 32*n := by
  rw [sum_product]
  have e := sum_le_card_nsmul (words true) (fun x => ∑ y ∈ words false, w (x,y)) n
    (fun x _ => h.max x false)
  rwa [cardinal,smul_eq_mul] at e

theorem rect {Y : Type*} (A : Finset X) (B : Finset Y) (p : X → Prop)
    (q : Y → Prop) [DecidablePred p] [DecidablePred q] (v : X × Y → ℕ) :
    (∑ z ∈ A ×ˢ B, ((if p z.1 then v z else 0) + (if q z.2 then v z else 0))) =
      (∑ x ∈ A with p x, ∑ y ∈ B, v (x,y)) + ∑ y ∈ B with q y, ∑ x ∈ A, v (x,y) := by
  rw [sum_add_distrib]
  congr 1
  · rw [sum_product,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : p x <;> simp [h]
  · rw [sum_product_right,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : q y <;> simp [h]

theorem Rates.focused (h : Rates w n) (i : D) (b : Bool) :
    (∑ z ∈ board, ((if z.1 i = b then w z else 0) +
      (if z.2 i ≠ b then w z else 0))) ≤ 32*n := by
  have a := sum_le_card_nsmul ((words true).filter fun x => x i = b)
    (fun x => ∑ y ∈ words false, w (x,y)) n (fun x _ => h.max x false)
  have c := sum_le_card_nsmul ((words false).filter fun y => y i ≠ b)
    (fun y => ∑ x ∈ words true, w (x,y)) n (by
      intro y _
      simpa only [h.swap y] using h.max y true)
  have e : ((words false).filter fun y => y i ≠ b).card = 16 := by
    cases b <;> simp [half]
  rw [half,smul_eq_mul] at a
  rw [e,smul_eq_mul] at c
  rw [rect (words true) (words false) (fun x => x i = b) (fun y => y i ≠ b)]
  exact (Nat.add_le_add a c).trans (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
