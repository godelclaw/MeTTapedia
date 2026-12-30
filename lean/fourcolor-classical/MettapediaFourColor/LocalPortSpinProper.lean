import MettapediaFourColor.LocalPortSpinPaint

/-!
# Proper fields for every number of bands
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)}

set_option maxRecDepth 8192 in
theorem field_checks : ∀ j, Sat (core ++ options) (face j) ∧ Sat strip (bandColour j) ∧
    ∀ x, face j (baseEnd x) ≠ capInk := by decide +kernel

theorem proper (h : Bounds H) (j : Fin 4) : Vertex.Proper H (before j) := by
  obtain ⟨a,b,c⟩ := field_checks j
  have t : Vertex.Proper (net n options) (before j) :=
    net_colour a (fun k => by rw [before_band]; exact b)
      (fun i => by rw [seam_colour]; exact c i)
  exact fun _ _ e => t (h.2 e)

theorem proper_after (h : Bounds H) (j : Fin 4) : Vertex.Proper H (after j) := by
  fin_cases j
  · exact proper h 1
  · exact proper h 2
  · exact proper h 3
  · change Vertex.Proper H (after 3)
    rw [next_zero]
    intro x y e
    have d : (pull (spin n).symm H).Adj (spin n x) (spin n y) := by
      change H.Adj ((spin n).symm (spin n x)) ((spin n).symm (spin n y))
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact e
    exact proper h.backwards 0 d

end
end FourColor.Augment.Local.Port.Vertex.Spin
