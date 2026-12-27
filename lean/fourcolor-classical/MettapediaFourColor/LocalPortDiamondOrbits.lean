import MettapediaFourColor.LocalPortDiamondCancellation
import MettapediaFourColor.LocalPortDiamondLast

/-!
# Two forbidden readings suffice for the count
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast
variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w v : Rim}

abbrev Clear (w : Rim) :=
  Same w c17 ∨ Same w c38 ∨ Same w c3 ∨ Same w c7 ∨ Same w c44 ∨ Same w c46

variable [Finite W] (disk : Divides H z) (cl : Closed H S)
  (edges : ∀ i, H.Adj (z i) (z (i + 1))) (no : ∀ p ∈ S, ¬Fill (p ∘ z))

include disk cl edges no

theorem exclude3 : ¬ Seen S z c3 := by
  have v := exclude36 disk cl no
  have a := exclude41 disk cl no v
  have b := exclude38 disk cl no a
  have d := exclude28 disk cl no b
  have out : ∀ u, Seen S z u → ¬ One u := by
    intro u h t
    exact t.elim (fun e => d (same cl h e)) fun e => a (same cl h e)
  intro h
  have zero := vanishes disk cl valid_first
    (fun _ hw => apply_law cl edges no firstBack firstAcross out hw) h
  exact positive_first.ne' zero

theorem stages : ¬ Seen S z c17 ∧ ¬ Seen S z c32 := by
  have a := exclude17 disk cl no (exclude3 disk cl edges no)
  have b := exclude35 disk cl no a
  have d := exclude12 disk cl no b
  exact ⟨a,exclude32 disk cl no d⟩

theorem exclude7 : ¬ Seen S z c7 := by
  have a := (stages disk cl edges no).2
  have out : ∀ u, Seen S z u → ¬ Two u := fun _ h t => a (same cl h t)
  intro h
  have zero := vanishes disk cl valid_second
    (fun _ hw => apply_law cl edges no secondBack secondAcross out hw) h
  exact positive_second.ne' zero

theorem evade (h : Seen S z w) : ¬ Clear w := by
  have a := exclude36 disk cl no
  have b := exclude41 disk cl no a
  have d := exclude38 disk cl no b
  have e := exclude3 disk cl edges no
  have ⟨f,g⟩ := stages disk cl edges no
  have m := exclude7 disk cl edges no
  have i := exclude44 disk cl no g
  have j := exclude46 disk cl no m
  rintro (t|t|t|t|t|t)
  · exact f (same cl h t)
  · exact d (same cl h t)
  · exact e (same cl h t)
  · exact m (same cl h t)
  · exact i (same cl h t)
  · exact j (same cl h t)

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
