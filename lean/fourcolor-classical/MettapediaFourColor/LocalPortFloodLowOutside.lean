import MettapediaFourColor.LocalPortFloodErase

/-!
# One missing low vertex and a missing neighbour suffice at every size
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] [Fintype W] {Y X U : Finset W}

/-- Keep all large vertices on the live side. A low vertex away from the
failed core cannot touch any of them, since deleting that vertex would
already colour the core. -/
theorem EraseLow.outside (erase : EraseLow H) (surf : Surface H)
    {a b : W} (low : H.degree a ≤ 6) (edge : H.Adj a b)
    (out : a ∉ Y) (outB : b ∉ Y) : FieldOn H Y := by
  classical
  by_contra fail
  obtain ⟨U,sub,⟨t,m⟩,hard,no⟩ := field_core surf.planar fail
  let V := U ∪ LargeFaces H
  have far {x y} (l : H.degree x ≤ 6) (live : x ∉ U) (xy : H.Adj x y) :
      H.degree y ≤ 6 := by
    by_contra! h
    obtain ⟨p,hp⟩ := erase h xy.symm l
    exact no ⟨p,fun _ _ g u v =>
      hp g (fun e => live (e ▸ u)) (fun e => live (e ▸ v))⟩
  have off {x} (n : x ∉ Y) (l : H.degree x ≤ 6) : x ∉ V := by
    intro k
    rcases Finset.mem_union.mp k with u|u
    · exact n (sub u)
    exact l.not_gt (Finset.mem_filter.mp u).2
  have seed : Reach H V a := ⟨off out low,b,off outB (far low (mt (@sub a) out) edge),edge⟩
  have single : Single H ∅ V := by
    intro i u _ x y ix iy ox oy
    have split {v} (h : v ∉ V) : v ∉ U ∧ H.degree v ≤ 6 := by
      exact ⟨fun k => h (Finset.mem_union.mpr (.inl k)),le_of_not_gt fun big =>
        h (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩)))⟩
    obtain ⟨xx,l⟩ := split ox
    have small := far l xx ix.symm
    have inside := (Finset.mem_union.mp u).resolve_right
      (fun z => small.not_gt (Finset.mem_filter.mp z).2)
    by_contra ne
    exact hard _ inside (fun h => h) (two small xx ix (Ne.symm ne) iy (.inl (split oy).1))
  have apart : Apart H ∅ V := fun _ _ r => False.elim r.2
  obtain ⟨_,p,_⟩ := first_risk surf.connected surf.around surf.twice apart single seed
    ⟨t,Finset.mem_union.mpr (.inl m),fun h => h⟩
  exact p.2

end Flood
end
end FourColor.Augment.Local.Port.Height
