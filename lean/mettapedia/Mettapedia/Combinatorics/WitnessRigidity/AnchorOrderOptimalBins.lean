import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCovering
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPointBins

/-!
# Optimality over all admissible pair reports, including reports that omit group labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

namespace Plane

variable {F : Type*} [Field F] {i j u : F}

variable [Fintype F]

variable [LinearOrder (Pt F)] {A : ℝ} (χ : Pt F × Pt F → Bool)

theorem minimum [Fintype K] (hF : 3 ≤ Fintype.card F) (ha : 2 ≤ A)
    {g : F → F → Pt F → K} (hg : Safe ((layout χ).frame.price A 1) g) :
    Fintype.card (Edges F × F) ≤ Fintype.card K := by
  have he : (Fintype.card F : ℝ)^3 ≤ Fintype.card (Pt F) := by
    rw [points,Nat.cast_pow]
  have h := compulsory (layout χ) ha hg hF (by positivity) he
  rw [size]
  exact_mod_cast h

theorem optimal (hF : 3 ≤ Fintype.card F) (ha : 2 ≤ A) :
    IsLeast {k : ℕ | ∃ g : F → F → Pt F → Fin k, Safe ((layout χ).frame.price A 1) g}
      (Fintype.card F * (Fintype.card F - 1) * Fintype.card F) := by
  rw [← size]
  constructor
  · let e := Fintype.equivFin (Edges F × F)
    exact ⟨fun i j p => e (bin i j p),fun i j a b p q hi hj h =>
      safe χ A i j a b p q hi hj (e.injective h)⟩
  rintro k ⟨g,hg⟩
  simpa only [Fintype.card_fin] using minimum χ hF ha hg

theorem rate_bound (R : F × Pt F → F × Pt F → Prop) {r : ℝ}
    (hr : Rate (cost R ((layout χ).frame.price A 1)) r) :
    r ≤ 3 * (Fintype.card F : ℝ)^3 := by
  simpa only [points,Nat.cast_pow] using
    (safe χ A).triple ((layout χ).frame.norm A 1) (fit F) hr

end Plane

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
