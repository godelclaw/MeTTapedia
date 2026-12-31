import MettapediaFourColor.LocalPortConfluence

/-!
# Three possible faults at a path and one at the opposite spoke
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable

theorem four_eq (f : Ink → ℤ) : four f = ∑ i, f i := by
  rw [show (Finset.univ : Finset Ink) = {(0,0),(1,0),(0,1),(1,1)} by decide +kernel,
    Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp only [four,add_assoc]

def cell (d : Bool) (w : Decagon.Rim) (p a b q h : Ink) : ℤ :=
  if allowsP w p then
    if allowsA w p a then
      if allowsB w b then
        if allowsQ w b q then earn d w p a b q h else 0
      else 0
    else 0
  else 0

def weight (d : Bool) (w : Decagon.Rim) (c : Fin 5 → Ink) : ℤ :=
  (if patch.miss 0 (.inr 1) w c then -price d else 0) +
  (if patch.miss 2 (.inr 3) w c then -price d else 0) +
  (if patch.miss 0 (.inr 4) w c then -price d else 0) +
  (if patch.miss 0 (.inl 8) w c then price d else 0)

private theorem book (r : ℤ) {a b c d e X Y Z V : Prop}
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] [Decidable e]
    [Decidable X] [Decidable Y] [Decidable Z] [Decidable V]
    (closed : ¬((a ∧ b ∧ c ∧ d ∧ e) ∧ ¬X ∧ ¬Y ∧ ¬Z ∧ ¬V)) :
    (if a then if b then if c then if d then if e then
      if X then (if ¬Y ∧ ¬Z ∧ ¬V then -r else 0)
      else if Y then (if ¬Z ∧ ¬V then -r else 0)
      else if Z then (if ¬V then -r else 0)
      else if V then r else 4194304
      else 0 else 0 else 0 else 0 else 0) =
    (if X ∧ (a ∧ b ∧ c ∧ d ∧ e) ∧ ¬Y ∧ ¬Z ∧ ¬V then -r else 0) +
    (if Y ∧ (a ∧ b ∧ c ∧ d ∧ e) ∧ ¬X ∧ ¬Z ∧ ¬V then -r else 0) +
    (if Z ∧ (a ∧ b ∧ c ∧ d ∧ e) ∧ ¬X ∧ ¬Y ∧ ¬V then -r else 0) +
    (if V ∧ (a ∧ b ∧ c ∧ d ∧ e) ∧ ¬X ∧ ¬Y ∧ ¬Z then r else 0) := by
  by_cases ha : a <;> simp [ha] at closed ⊢
  by_cases hb : b <;> simp [hb] at closed ⊢
  by_cases hc : c <;> simp [hc] at closed ⊢
  by_cases hd : d <;> simp [hd] at closed ⊢
  by_cases he : e <;> simp [he] at closed ⊢
  by_cases hx : X <;> by_cases hy : Y <;> by_cases hz : Z <;> by_cases hv : V <;>
    simp [hx,hy,hz,hv] at closed ⊢

theorem cell_eq (d : Bool) {w : Decagon.Rim} (no : ∀ c, ¬ patch.accepts w c)
    (p a b q h : Ink) :
    cell d w p a b q h = weight d w (paint5 p a b q h) := by
  have bad := no (paint5 p a b q h)
  rw [finish] at bad
  simp only [weight,missP,missMiddle,missQ,missV,cell,earn]
  unfold regular at *
  exact book (price d) bad

def assignmentEquiv : (Ink × Ink × Ink × Ink × Ink) ≃ (Fin 5 → Ink) where
  toFun t := paint5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  invFun c := (c 1, c 2, c 3, c 4, c 0)
  left_inv _ := rfl
  right_inv c := by funext i; fin_cases i <;> rfl

theorem total (d : Bool) {w : Decagon.Rim} (no : ∀ c, ¬ patch.accepts w c) :
    income d w = ∑ c, weight d w c := by
  have expand : (∑ c, weight d w c) =
      ∑ p, ∑ a, ∑ b, ∑ q, ∑ h, cell d w p a b q h := by
    rw [← Equiv.sum_comp assignmentEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
    exact (cell_eq d no p a b q h).symm
  simp only [income, expand, four_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : allowsP w p
  · rw [ite_eq_left hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : allowsA w p a
    · rw [ite_eq_left ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : allowsB w b
      · rw [ite_eq_left hb]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : allowsQ w b q
        · simp only [cell, ite_eq_left hp, ite_eq_left ha, ite_eq_left hb, ite_eq_left hq]
        · simp only [cell, ite_eq_left hp, ite_eq_left ha, ite_eq_left hb, ite_eq_right hq,
            Finset.sum_const_zero]
      · simp only [cell, ite_eq_left hp, ite_eq_left ha, ite_eq_right hb, Finset.sum_const_zero]
    · simp only [cell, ite_eq_left hp, ite_eq_right ha, Finset.sum_const_zero]
  · simp only [cell, ite_eq_right hp, Finset.sum_const_zero]

end
end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
