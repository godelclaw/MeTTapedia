import MettapediaFourColor.LocalPortTick

/-!
# Replaying and counting the ten fillings

Run one exchange at each step. After ten steps only the readings
on the selected and protected sites are guaranteed to return.
The colouring deeper in the disk can change.

With all protected readings prescribed, there are equally many
complete witnesses for each of the ten fillings. The injection
for each transition is the exchange itself, with the same root
and difference for the inverse.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace PlanarCuts
namespace Pentagon
variable (b : Pentagon H p z s)

open Fin.NatCast

def run (H : SimpleGraph W) (z : Fin k → W) (s : Ten.Site → Fin k) (e : Ten.Palette)
    (t : Ten.Phase) (q : W → Ink) : ℕ → W → Ink
  | 0 => q
  | n+1 => tick H z s e (t+n) (run H z s e t q n)

variable {r : W → Ink}
include b

theorem replay (path : Vertex.Route H p q) (at_t : q ∘ z ∘ s = Ten.paint e t) (n : ℕ) :
    let f := run H z s e t q
    Vertex.Route H q (f n) ∧ f n ∘ z ∘ s = Ten.paint e (t+n) ∧ Holds z s q (f n) ∧
      Vertex.Step H (f n) (f (n+1)) := by
  induction n with
  | zero =>
    simp only [run,Nat.cast_zero,add_zero]
    exact ⟨.refl,at_t,fun _ _ => rfl,(b.advance path at_t).1⟩
  | succ n ih =>
    obtain ⟨travel,now,fixed,move⟩ := ih
    obtain ⟨_,after,holds⟩ := b.advance (path.trans travel) now
    have chain := travel.tail move
    have eq : run H z s e t q (n+1) ∘ z ∘ s = Ten.paint e (t+↑(n+1)) := by
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      exact after
    exact ⟨chain,eq,fixed.trans holds,(b.advance (path.trans chain) eq).1⟩

theorem refill (path : Vertex.Route H p q) (target : valid v)
    (first : v 0 = q (z (s 0))) (last : v 4 = q (z (s 4))) :
    ∃ r, Vertex.Route H q r ∧ r ∘ z ∘ s = v ∧ Holds z s q r := by
  have ne : q (z (s 0)) ≠ q (z (s 4)) := (b.side 4 _ path).symm
  obtain ⟨e,x,y⟩ := Ten.names _ _ ne
  obtain ⟨i,a⟩ := Ten.read e (b.legal path) x.symm y.symm
  obtain ⟨j,h⟩ := Ten.read e target (first.trans x.symm) (last.trans y.symm)
  obtain ⟨travel,showing,fixed,_⟩ := b.replay path a (j-i).val
  rw [Fin.cast_val_eq_self,add_sub_cancel,← h] at showing
  exact ⟨_,travel,showing,fixed⟩

variable [Fintype W]

def fibre (H : SimpleGraph W) (p : W → Ink) (z : Fin k → W) (s : Ten.Site → Fin k)
    (r : W → Ink) (e : Ten.Palette) (t : Ten.Phase) :=
  Finset.univ.filter fun q =>
    Vertex.Route H p q ∧ q ∘ z ∘ s = Ten.paint e t ∧ Holds z s r q

omit b [NeZero k] in
theorem mem : q ∈ fibre H p z s r e t ↔
    Vertex.Route H p q ∧ q ∘ z ∘ s = Ten.paint e t ∧ Holds z s r q := by
  simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and]

theorem nondecreasing (i j : Ten.Phase) :
    (fibre H p z s r e i).card ≤ (fibre H p z s r e j).card := by
  have step (u : Ten.Phase) : (fibre H p z s r e u).card ≤
      (fibre H p z s r e (u+1)).card := by
    refine Finset.card_le_card_of_injOn (tick H z s e u) ?_ ?_
    · intro x hx
      obtain ⟨path,at_u,fixed⟩ := mem.mp hx
      obtain ⟨move,next,hold⟩ := b.advance path at_u
      exact mem.mpr ⟨path.tail move,next,fixed.trans hold⟩
    intro x hx y hy eq
    have h := congrArg (tick H z s e u) eq
    rwa [tick_twice (Vertex.route_proper b.ok (mem.mp hx).1),
      tick_twice (Vertex.route_proper b.ok (mem.mp hy).1)] at h
  have chain (n : ℕ) : (fibre H p z s r e i).card ≤ (fibre H p z s r e (i+n)).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      exact ih.trans (step _)
  simpa only [Fin.cast_val_eq_self,add_sub_cancel] using chain (j-i).val

theorem uniform (i j : Ten.Phase) :
    (fibre H p z s r e i).card = (fibre H p z s r e j).card :=
  le_antisymm (b.nondecreasing i j) (b.nondecreasing j i)

end Pentagon
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
