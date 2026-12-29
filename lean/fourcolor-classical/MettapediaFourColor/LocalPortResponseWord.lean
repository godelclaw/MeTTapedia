import MettapediaFourColor.LocalPortOppositeBudget

/-!
# Opening a spoke after the same path insertion

Read the seven colours in the order of the hub's rim. At the two
ends of the inserted path, its neighbours on the boundary of the
hole occupy positions 4 and 1 of the rim. A spoke can be opened if
and only if its colour occurs exactly once after this insertion.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev trial (w : Rim) (a b c : Ink) : Word 7 :=
  ![c, w 4, w 5, w 6, w 7, a, b]

def fee (w : Rim) (i : Fin 7) : ℤ :=
  Triple.sumPath (inner w 0) fun a b c => uniqueAt (trial w a b c) i

theorem fee_eq (w : Rim) (i : Fin 7) :
    fee w i = ∑ a, ∑ b, ∑ c, if Triple.path (inner w 0) a b c
      then uniqueAt (trial w a b c) i else 0 := Triple.sumPath_eq _ _

theorem fee_fix (w : Rim) (i : Fin 7) (x y : Ink) :
    fee (fix x y ∘ w) i = fee w i := by
  let e := Equiv.ofBijective (fix x y) ⟨fix_inj _ _,fix_surj _ _⟩
  rw [fee_eq,fee_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
    Fintype.sum_equiv e _ _ fun c => ?_
  have t : trial (fix x y ∘ w) (e a) (e b) (e c) = fix x y ∘ trial w a b c := by
    funext j
    fin_cases j <;> rfl
  rw [t]
  have u : Triple.path (inner (fix x y ∘ w) 0) (e a) (e b) (e c) ↔
      Triple.path (inner w 0) a b c := by
    change Triple.path (fix x y ∘ inner w 0) (e a) (e b) (e c) ↔ _
    simp only [e,Equiv.ofBijective_apply,Triple.path,Triple.left,Triple.middle,
      Triple.right, Function.comp_apply,ne_eq,(fix_inj x y).eq_iff]
  simp only [u,uniqueAt,Function.comp_apply,(fix_inj x y).eq_iff]

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
