import MettapediaFourColor.LocalPortThrough

/-!
# Switching the opposite pair between two visits

If a switch changes two positions i and j, there is another move
from the same starting colouring. On the boundary it switches just
the opposite pair of colours between i and j. In the exterior it
uses entire components, even if a component visits the rim many times.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin n → W} {i j : Fin n} {a : Ink}

def trade (w : Word n) (a : Ink) (i j : Fin n) : Word n := fun k =>
  if between i j k ∧ bit a (w k) ≠ bit a (w i) then w k + a else w k

omit [NeZero n] in
theorem linked_bit {u v : W} (e : (Vertex.chains H p a).Reachable u v) :
    bit a (p v) = bit a (p u) := by
  rcases Vertex.two_colours e with h|h
  · rw [h]
  rw [h]
  exact (show ∀ x t : Ink, bit t (x+t) = bit t x by decide +kernel) _ _

variable [Finite W]

theorem Divides.trade (disk : Divides H z) (ok : Vertex.Proper H p)
    (nz : a ≠ 0) (e : (Vertex.chains H p a).Reachable (z i) (z j)) :
    ∃ r, Vertex.Route H p r ∧ r ∘ z = Dual.trade (p ∘ z) a i j := by
  classical
  let J := Vertex.chains H p a
  let hit (x : Fin n) := between i j x ∧ bit a (p (z x)) ≠ bit a (p (z i))
  let change (u : W) := ∃ x, hit x ∧ J.Reachable (z x) u
  let r (u : W) := if change u then p u + a else p u
  refine ⟨r, Vertex.translate ok nz ?_ ?_, ?_⟩
  · intro u
    unfold r
    split <;> simp
  · intro u v edge
    by_cases h : p u + p v = a
    · have l : J.Adj u v := ⟨edge,h⟩
      have agree : change u ↔ change v := by
        exact ⟨fun ⟨x,m,k⟩ => ⟨x,m,k.trans l.reachable⟩,
          fun ⟨x,m,k⟩ => ⟨x,m,k.trans l.symm.reachable⟩⟩
      simp only [r,agree]
      split
      · exact (show ∀ x y b : Ink, x+y = b ↔ x+b+(y+b) = b by decide +kernel) _ _ _
      exact Iff.rfl
    refine iff_of_false h ?_
    have d := ok edge
    simp only [r]
    have e₀ := (show ∀ x y b : Ink, x ≠ y → x+y ≠ b →
      x+b+(y+b) ≠ b ∧ x+b+y ≠ b ∧ x+(y+b) ≠ b by decide +kernel) _ _ _ d h
    split <;> split
    · exact e₀.1
    · exact e₀.2.1
    · exact e₀.2.2
    exact h
  · funext y
    have read : change (z y) ↔ hit y := by
      refine ⟨?_,fun m => ⟨y,m,.rfl⟩⟩
      rintro ⟨x,⟨mid,side⟩,path⟩
      have sub : J ≤ H := fun _ _ h => h.1
      exact ⟨disk.through sub e (fun h => side (linked_bit h)) path mid,
        (linked_bit path).trans_ne side⟩
    change (if change (z y) then p (z y) + a else p (z y)) =
      (if hit y then p (z y) + a else p (z y))
    by_cases h : hit y
    · exact (ite_eq_left (read.mpr h)).trans (ite_eq_left h).symm
    exact (ite_eq_right (mt read.mp h)).trans (ite_eq_right h).symm

end
end FourColor.Augment.Local.Port.Dual
