import MettapediaFourColor.LocalPortTwiceAt

/-!
# Opening a trapped heptagon from either side

In each of the two rigid words request a turn in the indicated
split. One return would leave zero open together with another
position. The other isolates one position of the moving colour
pair. After that change, there is a second exchange admitting
the new opening and a further slide.
-/
namespace FourColor.Augment.Local.Port.Dual.Seven
open Mettapedia.GraphTheory.FourColor RimWord Port.Dual.Cycle
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency false

abbrev trapExit (w : W) (a : Ink) (i r j x y z : I) (b : Ink) (s : I) :=
  a ≠ 0 ∧ w 0 = 0 ∧ (∀ l, l ≠ 0 → 0 ≠ w l) ∧ Turn w a i ∧
  (∀ t, Turn w a t → bit a (w i) ≠ bit a (w t) →
    alone w a i t r ∨ (freeAt (half w a i t 1) 0 ∧ ∃ k, k ≠ 0 ∧ freeAt (half w a i t 1) k)) ∧
  let v := spot w a r
  v j = a ∧ (∀ l, l ≠ j → a ≠ v l) ∧
    twiceAt v b s (fun z => freeAt z j ∧ (freeAt z x ∨ freeAt z y))
      (fun v => freeAt v x ∨ freeAt v z)

theorem backwards : trapExit arm₁ B 0 2 6 2 3 4 C 6 := by
  unfold trapExit twiceAt offer Port.Dual.Cycle.freeAt
  decide +kernel

theorem forwards : trapExit arm₂ A 1 5 1 5 4 3 B 0 := by
  unfold trapExit twiceAt offer Port.Dual.Cycle.freeAt
  decide +kernel

end FourColor.Augment.Local.Port.Dual.Seven
