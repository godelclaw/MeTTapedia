import MettapediaFourColor.StraightPoleWord

/-!
# Install a rim with one common exterior neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port Port.Dual RimWord Port.Wheel
open Fin.NatCast
variable {n : ℕ}

omit [G.LocallyFinite] in
theorem install_rim {z : Index n → W} {w : W} {p : W → Ink}
    (other_pole : ∀ i, z i ≠ w) (inj : Function.Injective z) (ok : Vertex.Proper G p)
    (ends : ∀ i y, G.Adj (z i) y → y = w ∨ y = z (i - 1) ∨ y = z (i + 1)) :
    ∃ q, Vertex.Proper G q ∧ (Thread.shell n).Ready (q ∘ z) ∧
      ∀ a, (∀ i, z i ≠ a) → q a = p a := by
  obtain ⟨t,off,good,ready⟩ := rim_choice n (p w)
  have pick (a : W) : ∃ c : Ink, (∀ i, z i = a → c = t i) ∧
      ((∀ i, z i ≠ a) → c = p a) := by
    by_cases h : ∃ i, z i = a
    · obtain ⟨i,rfl⟩ := h
      exact ⟨t i,fun j e => congrArg t (inj e).symm,fun no => (no i rfl).elim⟩
    exact ⟨p a,fun i e => (h ⟨i,e⟩).elim,fun _ => rfl⟩
  choose q at_site other using pick
  have eq (i) : q (z i) = t i := at_site _ i rfl
  refine ⟨q,?_,(show q ∘ z = t from funext eq).symm ▸ ready,other⟩
  have same {y} (i) (e : G.Adj (z i) y) : q (z i) ≠ q y := by
    rw [eq]
    rcases ends i y e with rfl|rfl|rfl
    · rw [other _ other_pole]
      exact off i
    · rw [eq]
      simpa only [sub_add_cancel] using (good (i - 1)).symm
    rw [eq]
    exact good i
  intro a b e
  by_cases u : ∃ i, z i = a
  · obtain ⟨i,rfl⟩ := u
    exact same i e
  by_cases v : ∃ i, z i = b
  · obtain ⟨i,rfl⟩ := v
    exact (same i e.symm).symm
  rw [other a (not_exists.mp u),other b (not_exists.mp v)]
  exact ok e

end
end FourColor.Augment.Local.Straight.Surround
