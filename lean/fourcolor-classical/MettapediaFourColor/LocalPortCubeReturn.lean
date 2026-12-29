import MettapediaFourColor.LocalPortCubeSchedule
import MettapediaFourColor.LocalPortCubeDirect

/-!
# An unavoidable odd return on one triangle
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

open Vertex.Exchange.Star.Double

variable {w : W → W → F2}

/-- The parity is local to the same triangle on every history. -/
theorem triangle (ok : Vertex.Proper H p) (e : Trace H p q w)
    {i j k} (x : H.Adj i j) (y : H.Adj j k) (t : H.Adj k i) :
    w i j + w j k + w k i = 1 ↔
      name p i j ≠ name q i j ∧ name p j k ≠ name q j k ∧ name p k i ≠ name q k i := by
  obtain ⟨b,hb⟩ := e.balance ok
  have two {i j} (ij : H.Adj i j) : w i j = b i + b j + flag p q (ink 3) i j :=
    (show ∀ x y z : F2, x=y+z → z=x+y by decide +kernel) _ _ _ (hb ij)
  have parity : w i j + w j k + w k i =
      flag p q (ink 3) i j + flag p q (ink 3) j k + flag p q (ink 3) k i := by
    rw [two x,two y,two t]
    exact (show ∀ a b c x y z : F2, (a+b+x)+(b+c+y)+(c+a+z)=x+y+z by decide +kernel)
      _ _ _ _ _ _
  rw [parity,← diff_eq.ne,← diff_eq.ne,← diff_eq.ne]
  exact (show ∀ i j k : Ink, pulse (ink 3) i j + pulse (ink 3) j k + pulse (ink 3) k i = 1 ↔
    i ≠ j ∧ j ≠ k ∧ k ≠ i by decide +kernel) (diff p q i) (diff p q j) (diff p q k)

/-- Fix a successful endpoint. There is one triangle which all histories
to that endpoint must cross with odd return parity. -/
theorem odd (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) (both : Linked H p z)
    (finish : Vertex.Proper H q) (fill : Chamber.Fill (q ∘ z)) :
    ∃ i j k, H.Adj i j ∧ H.Adj j k ∧ H.Adj k i ∧
      ∀ w, Trace H p q w → w i j + w j k + w k i = 1 := by
  obtain ⟨i,j,k,x,y,t,h⟩ := turns disk ring ok word both finish fill
  exact ⟨i,j,k,x,y,t,fun _ e => (triangle ok e x y t).mpr h⟩

/-- Unlimited phases which respect all the original direction classes
can fill the two holes precisely when one actual component suffices. -/
theorem collapse (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) :
    (∃ q, Free H p q ∧ Chamber.Fill (q ∘ z)) ↔
    (∃ q, Vertex.Step H p q ∧ Chamber.Fill (q ∘ z)) := by
  constructor
  · rintro ⟨q,h,f⟩
    apply direct word
    intro both
    have ind := (independent_free ok).mpr h
    obtain ⟨_,_,_,_,t⟩ := three ind
    exact no_turn ind (turns disk ring ok word both t.choose_spec.1.2.1 f)
  rintro ⟨q,h,f⟩
  have finish : Vertex.Proper H q := by
    obtain ⟨a,_,r,rfl⟩ := h
    exact Vertex.flip_proper ok
  exact ⟨q,(independent_free ok).mp ((independent_iff disk ok finish).mpr (step_small h)),f⟩

end
end FourColor.Augment.Local.Port.Vertex.Cube
