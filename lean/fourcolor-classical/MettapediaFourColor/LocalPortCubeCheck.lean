import MettapediaFourColor.LocalPortCubeWords

/-!
# The six positions of a doubly linked pair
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

def Screen (q : Word 6) : Prop :=
  let w := fun i => doubleWord i + q i
  q 0 ≠ q 1 → q 1 ≠ q 2 → q 2 ≠ q 3 → q 3 ≠ q 4 → q 4 ≠ q 5 → q 5 ≠ q 0 →
    half w (ink 1) 2 = 0 →
    half w (ink 2) 1 = 0 →
    half w (ink 1) 0 = half w (ink 1) 3 →
    half w (ink 2) 0 = half w (ink 2) 3 →
    half w (ink 3) 0 = half w (ink 3) 3 →
    (half w (ink 3) 0 = 0 ∨ half w (ink 3) 1 = 0) →
    even w 0 (ink 1) → even w 0 (ink 2) →
    ¬ Chamber.Fill q

instance (q : Word 6) : Decidable (Screen q) := by
  unfold Screen
  dsimp only
  infer_instance

theorem test : ∀ a b c d t : Ink, Screen ![0,a,b,c,d,t] := by decide +kernel

theorem screen {u : Word 6} (e : u 0 = 0) : Screen u := by
  have eq : u = ![0,u 1,u 2,u 3,u 4,u 5] := by
    funext j
    fin_cases j
    · exact e
    all_goals rfl
  rw [eq]
  exact test _ _ _ _ _

end
end FourColor.Augment.Local.Port.Vertex.Cube
