import Mettapedia.Combinatorics.WitnessRigidity.TwinCount
import Mettapedia.Combinatorics.WitnessRigidity.TwinFiber
import Mettapedia.Combinatorics.WitnessRigidity.ClashStrict

/-!
# A regular derivative at a single legal input excludes half size
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

open Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

theorem single (q : Quadratic Q) (s : Exact Q)
    (x b : Vec I) (v : Valid x b) (inj : Regular (move Q x) b)
    (small : 2 * Clash.supportSize x < Fintype.card I) :
    Fintype.card I < 2 * finrank F Z := by
  classical
  by_contra! n
  obtain ⟨u,i,j⟩ := Clash.endpoints x
  have l (y) : ∃ z, move Q x (u,y,z) = 0 := by
    simp only [move_value,s (x+u) y]
    exact signs_valid i y
  have r (y) : ∃ z, move Q x (-u,y,z) = 0 := by
    simp only [move_value,← sub_eq_add_neg,s (x-u) y]
    exact signs_valid j y
  obtain ⟨w,vw⟩ := (s x b).mpr v
  obtain ⟨e,f,h,g⟩ := affine_graph (move_quad q x) inj (power n) u l r w
  let := Fintype.ofFinite {y : Vec I // Valid x y}
  have d (z) : Valid x (b+f z) := by
    apply (s x _).mp
    exact ⟨w+z,by simpa only [move_value,add_zero,vw] using g z⟩
  let code (z : Z) : {y : Vec I // Valid x y} := ⟨b+f z,d z⟩
  have cap := (Fintype.card_le_of_injective code (fun _ _ t =>
    h (add_left_cancel (congrArg Subtype.val t)))).trans (Clash.row_cap x)
  have k := Nat.mul_le_mul cap cap
  rw [← e,← pow_add] at k
  have w : 3^Fintype.card I ≤ 3^(2*Clash.supportSize x) := by
    simpa only [Vec,F,ZMod.card,Fintype.card_fun,two_mul] using k
  exact (Nat.pow_lt_pow_right (by decide : 1 < 3) small).not_ge w

theorem sparse (q : Quadratic Q) (s : Exact Q)
    (x : Vec I) (inj : ∀ z, Function.Injective (fun y => Q (x,y,z)))
    (small : 2 * Clash.supportSize x < Fintype.card I) :
    Fintype.card I < 2 * finrank F Z := by
  apply single q s x 0 (by simp [Valid]) _ small
  exact regular_all (move_quad q x) (by simpa only [move_value,add_zero] using inj) _

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
