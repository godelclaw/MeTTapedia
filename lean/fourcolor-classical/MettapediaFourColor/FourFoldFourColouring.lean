import MettapediaFourColor.EulerianFourStarReconstruction

/-!
# Four-colouring reconstruction needs only one shared opposite pair

The native fold identifies two opposite neighbours. In any complete
four-colouring of its output, at most three colours occur around the
deleted hub. A fourth colour restores the hub while preserving the whole
exterior assignment. No even-path hypothesis is needed for this palette.
-/

namespace FourColor.FourFoldFourColouring

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable

theorem unused (a b c : Fin 4) : ∃ fresh : Fin 4, fresh ≠ a ∧ fresh ≠ b ∧ fresh ≠ c := by
  let used : Finset (Fin 4) := {a,b,c}
  have bound : used.card ≤ 3 := Finset.card_le_three
  have missing : ∃ fresh : Fin 4, fresh ∉ used := by
    by_contra all
    push_neg at all
    have full : (Finset.univ : Finset (Fin 4)) ⊆ used := fun x _ => all x
    have count := Finset.card_le_card full
    simp only [Finset.card_univ,Fintype.card_fin] at count
    omega
  obtain ⟨fresh,outside⟩ := missing
  refine ⟨fresh,?_⟩
  simpa only [used,Finset.mem_insert,Finset.mem_singleton,not_or] using outside

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 4 ≤ degree R v)

theorem reconstruct (legal : LegalPair R d)
    (C : (rotationPrimalGraph (reduced R d geometry four minimum legal)).Coloring (Fin 4)) :
    ∃ D : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v, v ≠ R.vertOf d → D v = C (vertexLabel R d legal v) := by
  let colour (v : V) := C (vertexLabel R d legal v)
  have pair : colour (neighbour R d 0) = colour (neighbour R d 2) := by
    apply congrArg C
    apply Subtype.ext
    exact (label_first R d).trans (label_third R d).symm
  obtain ⟨fresh,h0,h1,h3⟩ := unused (colour (neighbour R d 0))
    (colour (neighbour R d 1)) (colour (neighbour R d 3))
  have unusedAt : ∀ v, (rotationPrimalGraph R).Adj (R.vertOf d) v → fresh ≠ colour v := by
    rintro v ⟨x,source,target⟩
    obtain ⟨i,rfl⟩ := hub_dart R d geometry four x source
    have eq : v = neighbour R d i := target.symm
    subst v
    fin_cases i
    · exact h0
    · exact h1
    · exact pair ▸ h0
    · exact h3
  let full : (rotationPrimalGraph R).Coloring (Fin 4) := .mk
    (fun v => if v = R.vertOf d then fresh else colour v) (by
      intro u v edge
      by_cases hu : u = R.vertOf d
      · subst u
        simpa [edge.ne.symm] using unusedAt v edge
      · by_cases hv : v = R.vertOf d
        · subst v
          simpa [hu] using (unusedAt u edge.symm).symm
        · simpa [hu,hv] using C.valid
            (edge_preserved_away R d geometry four minimum legal hu hv edge))
  refine ⟨full,fun v away => ?_⟩
  change (if v = R.vertOf d then fresh else colour v) = colour v
  simp only [if_neg away]

end
end FourColor.FourFoldFourColouring
