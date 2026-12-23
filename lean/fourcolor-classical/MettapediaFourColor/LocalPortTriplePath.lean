import MettapediaFourColor.LocalPortMomentTriangle

/-!
# Changing the hub colour on one side of a row

The seven exposed sites are the hub, the left flank, four seams
and the right flank. The three removed fives form a path. Keep a
complete assignment to that path when testing the alternative hub
colour. The rest of the hub's neighbours are tested separately.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Rim := Word 7

abbrev left (w : Rim) (a : Ink) := a ≠ w 1 ∧ a ≠ w 2 ∧ a ≠ w 3
abbrev middle (w : Rim) (a b : Ink) := b ≠ a ∧ b ≠ w 3 ∧ b ≠ w 4
abbrev right (w : Rim) (b c : Ink) := c ≠ b ∧ c ≠ w 4 ∧ c ≠ w 5 ∧ c ≠ w 6

abbrev path (w : Rim) (a b c : Ink) := left w a ∧ middle w a b ∧ right w b c

abbrev free (w : Rim) (a b c h : Ink) :=
  h ≠ w 1 ∧ h ≠ w 6 ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c

abbrev opening (w : Rim) (a b c : Ink) := w 0 ≠ a ∧ w 0 = b ∧ w 0 ≠ c
abbrev fill (w : Rim) := ∃ a b c, path w a b c ∧ free w a b c (w 0)

def sumPath (w : Rim) (u : Ink → Ink → Ink → ℤ) : ℤ :=
  Triangle.four fun a => if left w a then
    Triangle.four fun b => if middle w a b then
      Triangle.four fun c => if right w b c then u a b c else 0
    else 0
  else 0

def offers (w : Rim) : ℤ :=
  sumPath w fun a b c => Triangle.four fun h => if free w a b c h then 1 else 0

def demand (w : Rim) : ℤ :=
  sumPath w fun a b c => if opening w a b c then 1 else 0

theorem sumPath_eq (w : Rim) (u : Ink → Ink → Ink → ℤ) :
    sumPath w u = ∑ a, ∑ b, ∑ c, if path w a b c then u a b c else 0 := by
  simp only [sumPath,Triangle.four_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases e : left w a
  · rw [ite_eq_left e]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with f
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [path,and_iff_right e,and_iff_right f]
    exact (Finset.sum_eq_zero fun c _ => ite_eq_right (fun k => f k.2.1)).symm
  rw [ite_eq_right e]
  exact (Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ite_eq_right (fun k => e k.1)).symm

theorem offers_eq (w : Rim) :
    offers w = ∑ a, ∑ b, ∑ c, ∑ h,
      if path w a b c ∧ free w a b c h then (1:ℤ) else 0 := by
  rw [offers,sumPath_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Triangle.four_eq]
  split_ifs with t
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp only [and_iff_right t]
  exact (Finset.sum_eq_zero fun h _ => ite_eq_right (fun k => t k.1)).symm

theorem demand_eq (w : Rim) :
    demand w = ∑ a, ∑ b, ∑ c, if path w a b c ∧ opening w a b c then (1:ℤ) else 0 := by
  rw [demand,sumPath_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [← ite_and]

theorem offers_fix (w : Rim) (x y : Ink) : offers (fix x y ∘ w) = offers w := by
  let e := Equiv.ofBijective (fix x y) ⟨fix_inj _ _,fix_surj _ _⟩
  rw [offers_eq,offers_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
    Fintype.sum_equiv e _ _ fun c => Fintype.sum_equiv e _ _ fun h => ?_
  simp only [e,Equiv.ofBijective_apply,path,left,middle,right,free,
    Function.comp_apply,ne_eq,(fix_inj x y).eq_iff]

theorem demand_fix (w : Rim) (x y : Ink) : demand (fix x y ∘ w) = demand w := by
  let e := Equiv.ofBijective (fix x y) ⟨fix_inj _ _,fix_surj _ _⟩
  rw [demand_eq,demand_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
    Fintype.sum_equiv e _ _ fun c => ?_
  simp only [e,Equiv.ofBijective_apply,path,left,middle,right,opening,
    Function.comp_apply,ne_eq,(fix_inj x y).eq_iff]

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
