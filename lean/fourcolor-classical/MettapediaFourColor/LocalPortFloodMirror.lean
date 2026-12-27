import MettapediaFourColor.LocalPortFloodTest

/-!
# Reflection in the short sector of a hexagonal wheel
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open Fin.NatCast
variable {z : Fin 11 → W}

/-- The reflection of a cut either keeps its indicated side or exchanges
the two sides. There is no prescribed label on the two banks. -/
theorem mirror_side (i j : Fin 11) :
    (∀ x, between (-i) (-j) (1-x) ↔ between i j x) ∨
    (∀ x, ¬between (-i) (-j) (1-x) ↔ between i j x) := by
  revert i j
  unfold FourColor.Augment.Local.Port.Dual.between
  decide +kernel

theorem mirror_disk (pl : Divides J z) : Divides J (fun i => z (1-i)) := by
  intro p a i turn
  have one (i : Fin 11) : 1-i = -i+1 := by rw [sub_eq_add_neg,add_comm]
  have two (i : Fin 11) : 1-(i+1) = -i := by rw [add_comm,← sub_sub,sub_self,zero_sub]
  have act : Turn (p ∘ z) a (-i) := by
    simpa only [Turn,Function.comp_apply,two i,one i] using Ne.symm turn
  obtain ⟨j,ne,other,b,flat,on⟩ := pl p a (-i) act
  refine ⟨-j,fun e => ne (by rw [← e,neg_neg]),?_,?_⟩
  · simpa only [Turn,Function.comp_apply,two (-j),one (-j),neg_neg] using Ne.symm other
  rcases mirror_side i (-j) with fixed|swap
  · refine ⟨b,flat,fun x => ?_⟩
    rw [on]
    simpa only [neg_neg] using fixed x
  refine ⟨fun x => b x + 1,fun u v h e => congrArg (· + 1) (flat h e),fun x => ?_⟩
  rw [show ∀ x : F2, x + 1 ≠ 0 ↔ ¬x ≠ 0 by decide +kernel,on]
  simpa only [neg_neg] using swap x

end Flood

end
end FourColor.Augment.Local.Port.Height
