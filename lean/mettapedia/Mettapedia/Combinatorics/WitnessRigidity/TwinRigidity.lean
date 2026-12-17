import Mettapedia.Combinatorics.WitnessRigidity.TwinRows
import Mettapedia.Combinatorics.WitnessRigidity.PaletteSigns

/-!
# Rigidity at every common regular center
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

open Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

theorem power (n : 2 * finrank F Z ≤ Fintype.card I) [DecidableEq I] :
    Fintype.card Z * Fintype.card Z ≤ Fintype.card (Vec I) := by
  rw [Energy.pow_card,← pow_add]
  simpa only [two_mul,Vec,Fintype.card_fun,F,ZMod.card] using
    Nat.pow_le_pow_right (by decide : 0 < 3) n

omit [Fintype I] [Fintype Z] in
theorem rows (q : Quadratic Q) (s : Exact Q) {x b : Vec I} (r : Regular Q b)
    (v : Signs x) : Rows (pos Q x b) (neg Q x b) := by
  apply make q x b r
  · exact fun y => (s x y).mpr (signs_valid v y)
  have f : Signs (-x) := by intro i; simpa using v i
  exact fun y => (s (-x) y).mpr (signs_valid f y)

theorem central (q : Quadratic Q) (s : Exact Q) {b : Vec I} (r : Regular Q b)
    (n : 2 * finrank F Z ≤ Fintype.card I) :
    Function.Injective (fun z => Q (0,b,z)) := by
  classical
  have v := rows q s r (x := 1) (by intro i; simp)
  obtain ⟨g⟩ := v.fill (power n)
  apply v.inj g
  intro z w e t
  apply sub_eq_zero.mp
  rw [avg q]
  simp [e]

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
