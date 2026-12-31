import MettapediaFourColor.LocalPortFiveSixFive

/-!
# Count each assignment once

Interior colours are actual names. The permutation of slots in
the product sum follows the order of the three low neighbours
and ends with the hub.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable

theorem four_eq (f : Ink → ℤ) : four f = ∑ i, f i := by
  rw [show (Finset.univ : Finset Ink) = {(0,0),(1,0),(0,1),(1,1)} by decide +kernel,
    Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp only [four,add_assoc]

def cell (w : Nine.Rim) (x y z h : Ink) : ℤ :=
  if allowX w x then
    if allowY w x y then
      if allowZ w y z then earn w x y z h else 0
    else 0
  else 0

def weight (w : Nine.Rim) (c : Fin 4 → Ink) : ℤ :=
  (if patch.miss 0 (.inl 5) w c then 16 else 0) +
  (if patch.miss 0 (.inl 6) w c then 16 else 0) -
  (if patch.miss 0 (.inr 1) w c then 36 else 0)

private theorem book {a b c d X U V : Prop}
    [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable X] [Decidable U] [Decidable V]
    (closed : ¬((a ∧ b ∧ c ∧ d) ∧ ¬X ∧ ¬U ∧ ¬V)) :
    (if a then if b then if c then if d then
      if X then (if ¬U ∧ ¬V then -36 else 0)
      else if U then (if ¬V then 16 else 0)
      else if V then 16 else 16384
      else 0 else 0 else 0 else 0 : ℤ) =
    (if U ∧ (a ∧ b ∧ c ∧ d) ∧ ¬X ∧ ¬V then 16 else 0) +
    (if V ∧ (a ∧ b ∧ c ∧ d) ∧ ¬X ∧ ¬U then 16 else 0) -
    (if X ∧ (a ∧ b ∧ c ∧ d) ∧ ¬U ∧ ¬V then 36 else 0) := by
  by_cases ha : a <;> simp [ha] at closed ⊢
  by_cases hb : b <;> simp [hb] at closed ⊢
  by_cases hc : c <;> simp [hc] at closed ⊢
  by_cases hd : d <;> simp [hd] at closed ⊢
  by_cases hx : X <;> by_cases hu : U <;> by_cases hv : V <;>
    simp [hx,hu,hv] at closed ⊢

theorem cell_eq {w : Nine.Rim} (no : ∀ c, ¬ patch.accepts w c) (x y z h : Ink) :
    cell w x y z h = weight w (paint4 x y z h) := by
  have bad := no (paint4 x y z h)
  rw [finish] at bad
  simp only [weight,missX,missU,missV,cell,earn]
  unfold regular at *
  exact book bad

def assignmentEquiv : (Ink × Ink × Ink × Ink) ≃ (Fin 4 → Ink) where
  toFun t := paint4 t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun c := (c 1, c 2, c 3, c 0)
  left_inv _ := rfl
  right_inv c := by funext i; fin_cases i <;> rfl

/-- Sum any local payment over exactly the joint interior choices.
The three preliminary filters can be shared by different objectives. -/
theorem transfer {w : Nine.Rim} (pay : Ink → Ink → Ink → Ink → ℤ)
    (amount : (Fin 4 → Ink) → ℤ)
    (agreeEach : ∀ x y z h,
      (if allowX w x then if allowY w x y then if allowZ w y z then
        pay x y z h else 0 else 0 else 0) = amount (paint4 x y z h)) :
    (four fun x => if allowX w x then
      four fun y => if allowY w x y then
        four fun z => if allowZ w y z then
          four fun h => pay x y z h
        else 0
      else 0
    else 0) = ∑ c, amount c := by
  let price x y z h :=
    if allowX w x then if allowY w x y then if allowZ w y z then
      pay x y z h else 0 else 0 else 0
  have expand : (∑ c, amount c) = ∑ x, ∑ y, ∑ z, ∑ h, price x y z h := by
    rw [← Equiv.sum_comp assignmentEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
    exact (agreeEach x y z h).symm
  simp only [expand, four_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : allowX w x
  · rw [ite_eq_left a]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases b : allowY w x y
    · rw [ite_eq_left b]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases d : allowZ w y z
      · simp only [price, ite_eq_left a, ite_eq_left b, ite_eq_left d]
      · simp only [price, ite_eq_left a, ite_eq_left b, ite_eq_right d, Finset.sum_const_zero]
    · simp only [price, ite_eq_left a, ite_eq_right b, Finset.sum_const_zero]
  · simp only [price, ite_eq_right a, Finset.sum_const_zero]

theorem total {w : Nine.Rim} (no : ∀ c, ¬ patch.accepts w c) :
    income w = ∑ c, weight w c :=
  transfer (w := w) (earn w) (weight w) (cell_eq no)

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
