import MettapediaFourColor.TreeBoundaryRepair

/-!
# Equality forced by complete shared colour observations

Two colours avoiding the same two distinct members of a three-colour
palette agree. For four colours, three distinct common forbidden colours
give the same conclusion. These elementary laws preserve the actual
shared values through a sequence of geometric contacts.
-/
namespace FourColor.PaletteForcing
open Color TreeBoundaryRepair

theorem pair : ∀ h a b x y : Color,
    a ≠ h → b ≠ h → x ≠ h → y ≠ h → x ≠ y →
    a ≠ x → a ≠ y → b ≠ x → b ≠ y → a = b := by
  intro h a b x y ah bh xh yh xy ax ay bx by_
  by_contra different
  let f : Fin 5 → Color := ![h,a,b,x,y]
  have injective : Function.Injective f := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm]
  have impossible : 5 ≤ 4 := by
    have card : Fintype.card Color = 4 := by decide +kernel
    simpa only [Fintype.card_fin,card] using Fintype.card_le_of_injective f injective
  omega

theorem triple : ∀ a b x y z : Color,
    x ≠ y → x ≠ z → y ≠ z → a ≠ x → a ≠ y → a ≠ z →
      b ≠ x → b ≠ y → b ≠ z → a = b := by
  intro a b x y z xy xz yz ax ay az bx by_ bz
  by_contra different
  let f : Fin 5 → Color := ![a,b,x,y,z]
  have injective : Function.Injective f := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm]
  have impossible : 5 ≤ 4 := by
    have card : Fintype.card Color = 4 := by decide +kernel
    simpa only [Fintype.card_fin,card] using Fintype.card_le_of_injective f injective
  omega

theorem row (h a b c : Color) (apart : Apart h a b c)
    (i j : Fin 3) (different : i ≠ j) : ![a,b,c] i ≠ ![a,b,c] j := by
  fin_cases i <;> fin_cases j <;> simp_all [Apart,ne_comm]

end FourColor.PaletteForcing
