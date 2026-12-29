import MettapediaFourColor.LocalPortCubeBoundary

/-!
# The six positions where two pentagons meet the exterior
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

def half (w : Word 6) (a : Ink) (i : Fin 6) :=
  pulse a (w i) (w (i+1)) + pulse a (w (i+1)) (w (i+2)) + pulse a (w (i+2)) (w (i+3))

/-- The accumulated changes on a half rim are the difference of the endpoint bits. -/
theorem leg {a : Ink} {b : W → F2} (m : Marks H p q a b) (ring : Rim H z) (i : Fin 6) :
    half (diff p q ∘ z) a i = b (z i) + b (z (i+3)) := by
  have line (j) : pulse a (diff p q (z j)) (diff p q (z (j+1))) =
      b (z j) + b (z (j+1)) := (m (ring j)).symm
  have e : ∀ j : Fin 6, j+1+1=j+2 ∧ j+2+1=j+3 := by decide
  unfold half
  simp only [Function.comp_apply]
  have s := line (i+1)
  have t := line (i+2)
  rw [(e i).1] at s
  rw [(e i).2] at t
  rw [line,s,t]
  exact (show ∀ x y z u : F2, x+y+(y+z)+(z+u) = x+u by decide +kernel) _ _ _ _

theorem circuit (disk : Contour.Integrates H) (ring : Rim H z) (small : ¬ Turns H p q)
    {a : Ink} (nz : a ≠ 0) : half (diff p q ∘ z) a 0 = half (diff p q ∘ z) a 3 := by
  obtain ⟨b,h⟩ := marked disk small nz
  rw [leg h ring,leg h ring,add_comm]
  rfl

theorem axis (disk : Contour.Integrates H) (ring : Rim H z) (small : ¬ Turns H p q)
    (ok : Vertex.Proper H q) {i : Fin 6} {a : Ink} (nz : a ≠ 0)
    (linked : (chains H p a).Reachable (z i) (z (i + 3))) : half (diff p q ∘ z) a i = 0 := by
  obtain ⟨b,h⟩ := marked disk small nz
  rw [leg h ring,h.along ok linked]
  exact (show ∀ x : F2, x+x = 0 by decide +kernel) _

theorem third (disk : Contour.Integrates H) (ring : Rim H z) (small : ¬ Turns H p q)
    (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) (word : p ∘ z = doubleWord) :
    half (diff p q ∘ z) (ink 3) 0 = 0 ∨ half (diff p q ∘ z) (ink 3) 1 = 0 := by
  obtain ⟨b,h⟩ := marked disk small (p := p) (q := q) (show ink 3 ≠ 0 by decide +kernel)
  let a := fun i => bit (ink 3) (p i)
  have order : a ∘ z = ![0,1,1,0,1,1] := by
    change (bit (ink 3)) ∘ (p ∘ z) = _
    rw [word]
    funext j
    fin_cases j <;> decide +kernel
  have carry ⦃i j⦄ (e : H.Adj i j) (eq : a i = a j) : b i = b j := by
    have same : name p i j = ink 3 :=
      (show ∀ u v : Ink, u ≠ v → bit (ink 3) u = bit (ink 3) v → u+v = ink 3 by
        decide +kernel) _ _ (ok e) eq
    exact h.along finish (Adj.reachable (G := chains H p (ink 3)) ⟨e,same⟩)
  have r := four_runs disk ring a b order carry
  rw [leg h ring,leg h ring]
  rcases r with r|r
  · left
    rw [r]
    exact (show ∀ x : F2, x+x = 0 by decide +kernel) _
  right
  rw [r]
  exact (show ∀ x : F2, x+x = 0 by decide +kernel) _

end
end FourColor.Augment.Local.Port.Vertex.Cube
