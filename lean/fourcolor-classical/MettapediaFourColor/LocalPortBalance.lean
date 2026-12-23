import MettapediaFourColor.LocalPortSpread

/-!
# Boundary multiplicities in a Kempe class

At any nonzero difference sort colourings by their return diagram.
Each row of this partition is constant in multiplicity under all
permitted masks. Adding rows recovers the same boundary measure for
each of the three differences.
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


variable [Fintype W] [DecidableEq W] {m : Fin k → Fin k} {t : Fin k → F2}
  {P : (W → Ink) → Prop} {w : Word k}

def bucket (H : SimpleGraph W) (P : (W → Ink) → Prop) (a : Ink) (z : Fin k → W)
    (w : Word k) (m : Fin k → Fin k) :=
  (Moment.slice H P).filter fun p => p ∘ z = w ∧ Reads H p a z m

def visits (H : SimpleGraph W) (P : (W → Ink) → Prop) (z : Fin k → W) (w : Word k) :=
  ((Moment.slice H P).filter fun p => p ∘ z = w).card

theorem member : p ∈ bucket H P a z w m ↔
    (Vertex.Proper H p ∧ P p) ∧ p ∘ z = w ∧ Reads H p a z m := by
  simp only [bucket,Moment.slice,Finset.mem_filter,Finset.mem_univ,true_and]

theorem supported (pos : 0 < (bucket H P a z w m).card) : Diagram w a m := by
  obtain ⟨p,h⟩ := Finset.card_pos.mp pos
  obtain ⟨_,rfl,u⟩ := member.mp h
  exact u.1

theorem transport (disk : PlanarCuts H z) (s : Moment.Stable H P) (nz : a ≠ 0)
    (yes : Selects m t) (h : p ∈ bucket H P a z w m) :
    applyMask H a z t p ∈ bucket H P a z (paint w a t) m := by
  obtain ⟨⟨ok,hp⟩,rfl,r⟩ := member.mp h
  have move := realize (t := t) (z := z) ok nz
  have path := move.route nz
  exact member.mpr ⟨⟨Vertex.route_proper ok path,(s ok path).mpr hp⟩,disk.on_rim r yes,
    keep ok nz move r⟩

theorem balanced (disk : PlanarCuts H z) (s : Moment.Stable H P) (nz : a ≠ 0)
    (yes : Selects m t) (w : Word k) :
    (bucket H P a z w m).card = (bucket H P a z (paint w a t) m).card := by
  refine Finset.card_bij (fun p _ => applyMask H a z t p)
    (fun p h => disk.transport s nz yes h)
    (fun _ _ _ _ h => (undo H a z t).injective h) ?_
  intro q h
  have k := disk.transport s nz yes h
  rw [twice] at k
  exact ⟨_,k,undo H a z t q⟩

theorem partition (disk : PlanarCuts H z) (P : (W → Ink) → Prop) (w : Word k) (a : Ink) :
    ∑ m, (bucket H P a z w m).card = visits H P z w := by
  let label (p : W → Ink) := (disk.read (p := p) (a := a)).exists.choose
  have spec (p) : Reads H p a z (label p) := (disk.read (p := p) (a := a)).exists.choose_spec
  let S := (Moment.slice H P).filter fun p => p ∘ z = w
  have e (m) : bucket H P a z w m = S.filter fun p => label p = m := by
    ext p
    have r : Reads H p a z m ↔ label p = m :=
      ⟨fun h => (spec p).unique h,fun h => h ▸ spec p⟩
    simp only [bucket,S,Finset.mem_filter,r,and_assoc]
  simp_rw [e]
  exact Finset.card_eq_sum_card_fiberwise (f := label) (s := S)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)|>.symm

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
