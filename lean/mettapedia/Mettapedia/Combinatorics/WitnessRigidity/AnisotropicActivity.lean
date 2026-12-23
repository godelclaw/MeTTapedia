import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicWitness

/-!
# Three shifts impose inconsistent activations on a singleton
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins


/-- Radial readings of the pair at displacement (1,y), plus a singleton.
The vertical reading is the second dual coordinate plus b times the
singleton reading. Its value on the singleton displacement is z. -/
def even (y a b z p q r : F) : Prop :=
  ∀ t : F, t ≠ 0 →
    readPair t (1+y) 1 (b*(1+y)) p +
    readPair t (y*(1+y)) 1 (b*(1+y)) q +
    readPair t a 0 z r = 0

instance (y a b z p q r : F) : Decidable (even y a b z p q r) := by
  unfold even
  infer_instance

theorem activity : ∀ y a z z' p q r : F,
    a ≠ 0 → even y a 0 z p q r → even y a 1 z' p q r → (z = 0 ↔ y ≠ 0) := by
  decide +kernel

theorem impossible (x y : F) (h : ∀ s : F, x+s*y = 0 ↔ s ≠ 0) : False := by
  revert x y
  decide

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
