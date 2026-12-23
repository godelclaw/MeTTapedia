import MettapediaFourColor.LocalPortShield
import MettapediaFourColor.LocalPortMoment

/-!
# Advancing one place around the ten fillings

One rule chooses the same root and the same colour difference for
every exterior witness of this named word. Only the component itself
needs to be read from the current colouring.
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

def Holds (z : Fin k → W) (s : Ten.Site → Fin k) (p q : W → Ink) :=
  ∀ u, protectedSite s u → q (z u) = p (z u)

def tick (H : SimpleGraph W) (z : Fin k → W) (s : Ten.Site → Fin k) (e : Ten.Palette)
    (t : Ten.Phase) (q : W → Ink) :=
  Vertex.flip H q (Ten.diff e t) (z (s (Ten.root t)))

omit [NeZero k] in
theorem tick_twice (ok : Vertex.Proper H q) :
    tick H z s e t (tick H z s e t q) = q := by
  funext u
  unfold tick
  rw [Vertex.flip,Vertex.flip,Moment.chains_eq ok]
  split <;> simp [add_assoc]

omit [NeZero k] in
theorem Holds.trans {r : W → Ink} (h : Holds z s p q) (g : Holds z s q r) :
    Holds z s p r :=
  fun i f => (g i f).trans (h i f)

include b

theorem effect (path : Vertex.Route H p q) (pulse : Pulse (q ∘ z ∘ s) v i j l a) :
    let r := Vertex.flip H q a (z (s j))
    r ∘ z ∘ s = v ∧ Holds z s q r := by
  have act (u : Ten.Site) :
      Vertex.flip H q a (z (s j)) (z (s u)) = v u := by
    rw [Vertex.flip]
    split
    next h =>
      have ⟨lo,hi⟩ := (b.footprint path pulse u).mp h
      exact (pulse.run _ lo hi).2.symm
    next h => exact (pulse.keep _ (mt (b.footprint path pulse u).mpr h)).symm
  refine ⟨funext act,?_⟩
  intro u hold
  rcases hold with rfl|rfl|far
  · exact (act 0).trans (pulse.keep 0 (fun h => (Fin.zero_le i).not_gt h.1))
  · exact (act 4).trans (pulse.keep 4 (fun h => (Fin.le_last l).not_gt h.2))
  exact ite_eq_right (b.confined path pulse (.inr (.inr (far _ _ _ pulse.ij pulse.jl))))

theorem advance (path : Vertex.Route H p q) (at_t : q ∘ z ∘ s = Ten.paint e t) :
    let r := tick H z s e t q
    Vertex.Step H q r ∧ r ∘ z ∘ s = Ten.paint e (t+1) ∧ Holds z s q r := by
  have h := Ten.pulse e t
  refine ⟨⟨_,h.nonzero,_,rfl⟩,?_⟩
  rw [← at_t] at h
  exact b.effect path h

theorem legal (path : Vertex.Route H p q) : valid (q ∘ z ∘ s) :=
  ⟨fun i => b.side i _ path,b.full _ path⟩

end Pentagon
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
