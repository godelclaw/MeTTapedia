import MettapediaFourColor.LocalPortDuplexWords

/-!
# What the six-site frequencies force at 216 edge assignments
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}
variable [Fintype W] [G.LocallyFinite] {R : Data G}

variable (l : Block G R x y z S)
include l

/-- The word A B A C B C has at least two distinct completions. -/
theorem seeds (m : Names a b c d) :
    ∃ p ∈ fibre S x y z (seed a b c) d d, ∃ q ∈ fibre S x y z (seed a b c) d d, p ≠ q := by
  have t := measured l.census 2
  change ((pool S z 8322).card : ℤ) = 768 at t
  have k := lower l.patch l.cl d d 8322 (w := seed a b c)
    (fun p hp => starting m (l.census.ok p hp))
  exact Finset.one_lt_card.mp (by omega)

theorem at_most (m : Names a b c d) (t : Ink) :
    (fibre S x y z (goal a b c d) t t).card ≤ 4 := by
  have n := measured l.census 14
  change ((pool S z 2176).card : ℤ) = 1536 at n
  have k := upper l.patch l.cl t t 2176 (w := goal a b c d) (fun u => ?_) (full_inj m)
  · omega
  have f : u ∘ goal a b c d = goal (u a) (u b) (u c) (u d) := by
    funext j
    fin_cases j <;> rfl
  rw [f]
  exact full_key (key_names m u)

/-- A second word supported by neither orientation of a locked disk. -/
theorem forbidden (m : Names a b c d) (hp : p ∈ S) (w : p ∘ z = ![a, b, c, d, a, d]) : False := by
  have n := measured l.census 13
  change ((pool S z 8200).card : ℤ) = 0 at n
  have e : (pool S z 8200).card > 0 :=
    Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,w.symm ▸ empty_key m⟩⟩
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
