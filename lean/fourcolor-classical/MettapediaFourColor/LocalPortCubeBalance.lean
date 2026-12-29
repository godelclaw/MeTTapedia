import MettapediaFourColor.LocalPortCubeTrace

/-!
# An invariant of the full history and an exact test for independence
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

variable {w : W → W → F2}

/-- Vertex differences on the given graph. -/
def Potential (H : SimpleGraph W) (w : W → W → F2) :=
  ∃ b : W → F2, ∀ ⦃i j⦄, H.Adj i j → b i + b j = w i j

theorem Potential.add {u v : W → W → F2} (x : Potential H u) (y : Potential H v) :
    Potential H (u + v) := by
  obtain ⟨a,l⟩ := x
  obtain ⟨b,h⟩ := y
  refine ⟨a+b,?_⟩
  intro i j ij
  simp only [Pi.add_apply,← l ij,← h ij,add_add_add_comm]

theorem Trace.balance (ok : Vertex.Proper H p) (e : Trace H p q w) :
    Potential H (flag p q (ink 3) + w) := by
  induction e with
  | start =>
    refine ⟨0,fun _ _ _ => ?_⟩
    simp only [Pi.zero_apply, Pi.add_apply, add_zero, flags]
    exact (show ∀ x : Ink, (0 : F2) = if x+x = ink 3 then 1 else 0 by decide +kernel) _
  | @next q r w a h phase ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b + bitChange q r a,?_⟩
    intro i j ij
    simp only [Pi.add_apply]
    rw [add_add_add_comm,hb ij,Pi.add_apply,Pi.add_apply,
      add_right_comm,← phase.parity ok (h.finish ok) ij,add_right_comm,add_assoc]

/-- Every cycle sees the same return parity on all paths with
the same ends. Independence is equivalent to even parity on cycles,
expressed by a single bit at each vertex. -/
theorem Trace.classify (ok : Vertex.Proper H p) (e : Trace H p q w) :
    Independent H p q ↔ Potential H w := by
  have clear (v : W → W → F2) : v + v = 0 := by
    funext i j
    exact (show ∀ b : F2, b+b = 0 by decide +kernel) _
  rw [classified ok (e.finish ok)]
  change Potential H (flag p q (ink 3)) ↔ _
  constructor
  · intro h
    simpa only [← add_assoc,clear,zero_add] using h.add (e.balance ok)
  intro h
  simpa only [add_assoc,clear,add_zero] using (e.balance ok).add h

theorem Trace.invariant {u v : W → W → F2}
    (ok : Vertex.Proper H p) (e : Trace H p q u) (f : Trace H p q v) :
    Potential H (u + v) := by
  have clear (w : W → W → F2) : w + w = 0 := by
    funext i j
    exact (show ∀ b : F2, b+b = 0 by decide +kernel) _
  have h := (e.balance ok).add (f.balance ok)
  rwa [add_add_add_comm,clear,zero_add] at h

end
end FourColor.Augment.Local.Port.Vertex.Cube
