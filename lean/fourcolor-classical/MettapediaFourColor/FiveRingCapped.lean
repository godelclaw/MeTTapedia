import MettapediaFourColor.HingeReturn
import MettapediaFourColor.CappedBandRowAssembly

/-!
# One band suffices as a smaller spherical target

Keep both indexed disks, including the registration of every port.
Any colouring of the one-band target gives compatible boundary words.
Return to the first rim before crossing the original band.
-/
namespace FourColor.FiveRingReturn
open SimpleGraph Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts FiveCylinder FiveBandPalette
open CappedBand GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Bool → Type*}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
  (R : ∀ s, RotationSystem (V s) (E s))
  (caps : ∀ s, Cap (R s) (capStep cycle s))

/-- The two complete cap colourings and one path of compatible rows
determine a colouring on the actual rotation. -/
theorem assembleCaps {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring Colour)
    (path : Run (n + 1) (C false ∘ (caps false).port) (C true ∘ (caps true).port)) :
    ∃ D : (primal cycle R caps 0 no_fixed n).Coloring Colour,
      ∀ s v, D (.inl ⟨s,v⟩) = C s v := by
  obtain ⟨f,l,r,around,bands⟩ := row_chain.mp path
  refine assembleRows cycle R caps 0 no_fixed C f l r ?_ ?_
  · intro j i
    rw [cycle_apply]
    exact around j i
  · intro i j
    rw [cycle_apply]
    exact (bands i).2.2 j

theorem inflate {n : ℕ} (size : 4 ≤ n)
    (C : (primal cycle R caps 0 no_fixed 0).Coloring Colour) :
    ∃ D : (primal cycle R caps 0 no_fixed n).Coloring Colour,
      ∀ v, D (.inl v) = C (.inl v) := by
  let a (r : Row 0) : Word := fun i => C (rowVertex cycle R caps 0 r i)
  have rings (r : Row 0) : rim (a r) := by
    intro i
    unfold a
    rw [← cycle_apply]
    exact C.valid (horizontal cycle R caps 0 no_fixed 0 r i)
  have ab : joins (a 0) (a (Fin.last 1)) := by
    refine ⟨rings _,rings _,fun i => ⟨?_,?_⟩⟩
    · exact (C.valid (vertical cycle R caps 0 no_fixed 0 0 i)).symm
    · rw [← cycle_apply]
      exact (C.valid (diagonal cycle R caps 0 no_fixed 0 0 i)).symm
  have path := Loop.from_one size ab
  let cut (s : Bool) : (rotationPrimalGraph (R s)).Coloring Colour :=
    .mk (fun v => C (.inl ⟨s,v⟩))
      (fun e => C.valid (cap_adjacent cycle R caps 0 no_fixed 0 s _ _ e))
  obtain ⟨D,same⟩ := assembleCaps R caps cut path
  exact ⟨D,fun v => same v.1 v.2⟩
end
end FourColor.FiveRingReturn
