import MettapediaFourColor.OddAntiprismSupply
import MettapediaFourColor.AntiprismIntrinsic

/-!
# All capped antiprisms from geometrically supplied fan reductions

Even rings use an alternating selection; odd rings use the three end
corrections. Both routes construct a smaller native Eulerian sphere and
restore the independent centres with one fourth colour. Rim length is
unbounded and every input has minimum degree five.
-/

namespace FourColor.FiniteAntiprism

open Mettapedia.GraphTheory.FourColor IntrinsicCliqueAtoms
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem all_four_colourable (n : ℕ) : (graph n).Colorable 4 := by
  rcases Nat.even_or_odd n with ⟨k,equal⟩ | ⟨k,equal⟩
  · have form : n = 2*k := by omega
    rw [form]
    exact OddAntiprism.four_colourable k
  · have form : n = 2*k+1 := by omega
    rw [form]
    exact four_colourable k

theorem atomic (n : ℕ) : IsAtom (graph n) Finset.univ :=
  AntiprismDarts.atomic (cycle n) 0 (no_fixed n) (by simp)

/-- The twelve-vertex, degree-five member is covered by the same odd-ring
law; it needs no separate colouring certificate. -/
theorem icosahedron_four_colourable : (graph 0).Colorable 4 := all_four_colourable 0

theorem not_eulerian_recognized (n : ℕ) :
    ¬ IntrinsicEulerianPieces.RecognizedPieces (graph n) Finset.univ := by
  intro recognized
  let H := graph n
  have base := recognized Finset.univ
    ⟨Finset.Subset.rfl,atomic n,fun t st ts _ => Finset.Subset.antisymm ts st⟩
  rcases base with small | ⟨_,_,even⟩
  · rw [Finset.card_univ,vertices] at small
    omega
  · let v : AntiprismDarts.Vertex (Fin (n+5)) := .inl (false,0)
    have parity := even (SphericalGraphIsomorphism.toUniv (G := H) v)
    rw [SimpleGraph.Iso.degree_eq] at parity
    have five : H.degree v = 5 := by
      change (rotationPrimalGraph (system n)).degree v = 5
      rw [← SimpleSphericalBacking.degree (system n)
        (AntiprismDarts.simple (cycle n) 0 (no_fixed n) (no_two n))]
      exact AntiprismDarts.degree_top _ _ _ _
    rw [five] at parity
    norm_num at parity

end
end FourColor.FiniteAntiprism
