import MettapediaFourColor.EdgeTurnPieces

/-!
# A bijection for all colourings and the exact multiplicity of a code
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open GoertzelV24FaceDualConnectedness

def pack (geo : Geometry R) (d : R.D) (C : (rotationPrimalGraph R).Coloring Color) :
    {b // Local R b} × Frame :=
  (⟨meaning R C,read_bits R geo C (denotes R C)⟩,start R geo d C)

theorem read_unique (C : V → Color) {b} (h : Displays R C b) : meaning R C = b := by
  ext e
  exact (by decide : ∀ u v : F2, (u = 1 ↔ v = 1) → u = v) _ _
    ((denotes R C e).trans (h e).symm)

/-- Choosing a first face coordinate frame is the only symmetry to undo. -/
def coding (geo : Geometry R) (simple : Function.Injective R.endpoints) (d : R.D) :
    (rotationPrimalGraph R).Coloring Color ≃ {b // Local R b} × Frame :=
  Equiv.ofBijective (pack R geo d) (by
    constructor
    · intro C T eq
      obtain ⟨hb,hs⟩ := Prod.mk.inj eq
      have ep : meaning R C = meaning R T := congrArg Subtype.val hb
      have hT : Displays R T (meaning R C) := ep.symm ▸ denotes R T
      exact congrArg Subtype.val ((bijective R geo d ⟨C,denotes R C⟩).1
        (a₁ := ⟨C,denotes R C⟩) (a₂ := ⟨T,hT⟩) hs)
    · rintro ⟨⟨b,hb⟩,f⟩
      obtain ⟨⟨C,h⟩,eq⟩ := (bijective R geo d (paint R geo simple hb)).2 f
      exact ⟨C,Prod.ext (Subtype.ext (read_unique R C h)) eq⟩)

include geo
theorem total (simple : Function.Injective R.endpoints) :
    Nat.card ((rotationPrimalGraph R).Coloring Color) = 24 * Nat.card {b // Local R b} := by
  rw [Nat.card_congr (coding R geo simple R.outer),Nat.card_prod,
    Nat.card_eq_fintype_card (α := Frame),twenty_four,mul_comm]


end
end FourColor.EdgeTurn
