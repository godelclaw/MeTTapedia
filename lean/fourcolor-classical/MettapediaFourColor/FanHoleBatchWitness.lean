import MettapediaFourColor.FanHoleBatchParity

/-!
# Whole-colouring readback from a partially parity-controlled quotient

The native output need not yet be Eulerian. If a complete three-colouring
is supplied later, every retained value is transported from that same
witness and every removed centre receives the fourth colour.
-/

namespace FourColor.FanHoleBatch

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (sites : I → Site R) [Fintype I] [DecidableEq I]
  (out : ParityOutput R sites)

def ParityOutput.retainedColouring
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) :
    ((rotationPrimalGraph R).induce (Kept sites)).Coloring (Fin 3) :=
  .mk (fun v => C (out.retained.symm v)) (fun edge => C.valid (out.preserved _ _ edge))

def ParityOutput.reconstruct (independent : Independent R sites)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) :
    (rotationPrimalGraph R).Coloring (Fin 4) := by
  let kept := out.retainedColouring R sites C
  let C' : ((rotationPrimalGraph R).induce ((Kept sites)ᶜᶜ)).Coloring (Fin 3) :=
    .mk (fun v => kept ⟨v.val,by simpa using v.property⟩) (fun h => kept.valid h)
  apply IndependentThreeColourExtension.reconstruct (rotationPrimalGraph R) (Kept sites)ᶜ _ C'
  intro u hu v hv
  change ¬ ∀ i, u ≠ (sites i).hub at hu
  change ¬ ∀ i, v ≠ (sites i).hub at hv
  push Not at hu hv
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  by_cases same : i = j
  · subst j
    exact SimpleGraph.irrefl _
  · exact (independent same).2

/-- Retained colours are read from one actual complete output witness. -/
theorem ParityOutput.reconstruct_kept (independent : Independent R sites)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) (v : ↥(Kept sites)) :
    out.reconstruct R sites independent C v.val = (C (out.retained.symm v)).castSucc := by
  have kept : ¬v.val ∈ (Kept sites)ᶜ := by simpa using v.property
  change IndependentThreeColourExtension.value (rotationPrimalGraph R) (Kept sites)ᶜ _ v.val = _
  unfold IndependentThreeColourExtension.value
  simp only [dite_eq_right kept]
  rfl

theorem ParityOutput.reconstruct_removed (independent : Independent R sites)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) (i : I) :
    out.reconstruct R sites independent C (sites i).hub = 3 := by
  have removed : (sites i).hub ∈ (Kept sites)ᶜ := fun h => h i rfl
  change IndependentThreeColourExtension.value (rotationPrimalGraph R) (Kept sites)ᶜ _ (sites i).hub = 3
  exact IndependentThreeColourExtension.value_removed _ _ _ removed

end
end FourColor.FanHoleBatch
