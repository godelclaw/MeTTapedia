import MettapediaFourColor.LocalPortJoin
import MettapediaFourColor.LocalPortMomentClass

/-!
# Reversible lift with no changes in hidden components

Saturate the ones of the boundary mask under edges joining equal
layers. This depends only on the layers, which a switch preserves.
The same saturation undoes the switch, giving a bijection on whole
colourings, including within a single Kempe class.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


variable {m : Fin k → Fin k} {t : Fin k → F2}

def layer (H : SimpleGraph W) (b : W → F2) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ b x = b y
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def spread (H : SimpleGraph W) (b : W → F2) (z : Fin k → W) (t : Fin k → F2)
    (x : W) : F2 :=
  if ∃ i, t i ≠ 0 ∧ (layer H b).Reachable (z i) x then 1 else 0

def applyMask (H : SimpleGraph W) (a : Ink) (z : Fin k → W) (t : Fin k → F2)
    (p : W → Ink) :=
  paint p a (spread H (bit a ∘ p) z t)

omit [NeZero k] in
theorem spread_flat : Flat H p a (spread H (bit a ∘ p) z t) := by
  intro u v e same
  have link : (layer H (bit a ∘ p)).Adj u v := ⟨e,same⟩
  have eq (b : W) :
      (layer H (bit a ∘ p)).Reachable b u ↔ (layer H (bit a ∘ p)).Reachable b v :=
    ⟨fun h => h.trans link.reachable,fun h => h.trans link.symm.reachable⟩
  simp only [spread,eq]

theorem spread_rim (disk : PlanarCuts H z) (read : Reads H p a z m)
    (yes : Selects m t) : spread H (bit a ∘ p) z t ∘ z = t := by
  obtain ⟨b,flat,rfl⟩ := disk.lift (read.selects.mp yes)
  have constant {x y} (e : (layer H (bit a ∘ p)).Reachable x y) : b x = b y := by
    rw [reachable_iff_reflTransGen] at e
    induction e with
    | refl => rfl
    | tail _ h ih => exact ih.trans (flat h.1 h.2)
  funext i
  simp only [Function.comp_apply,spread]
  split
  · next h =>
      obtain ⟨j,ne,e⟩ := h
      exact (show ∀ x : F2, x ≠ 0 → 1 = x by decide +kernel) _ (ne ∘ (constant e).trans)
  next h => exact (not_not.mp (fun e => h ⟨i,e,.refl _⟩)).symm

omit [NeZero k] in
theorem twice (p : W → Ink) (a : Ink) (b : W → F2) :
    paint (paint p a b) a b = p := by
  rw [paint_add]
  funext x
  simp [paint]

omit [NeZero k] in
theorem undo (H : SimpleGraph W) (a : Ink) (z : Fin k → W) (t : Fin k → F2) :
    Function.Involutive (applyMask H a z t) := by
  intro p
  have eq : bit a ∘ applyMask H a z t p = bit a ∘ p := funext fun _ => paint_bit _
  change paint _ _ (spread H (bit a ∘ applyMask H a z t p) z t) = _
  rw [eq]
  exact twice _ _ _

omit [NeZero k] in
theorem realize [Finite W] (ok : Vertex.Proper H p) (nz : a ≠ 0) :
    sweep H a p (applyMask H a z t p) := Flat.run ok nz spread_flat

theorem on_rim (disk : PlanarCuts H z) (read : Reads H p a z m) (yes : Selects m t) :
    applyMask H a z t p ∘ z = paint (p ∘ z) a t := by
  change paint (p ∘ z) a (spread H (bit a ∘ p) z t ∘ z) = _
  rw [disk.spread_rim read yes]

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
