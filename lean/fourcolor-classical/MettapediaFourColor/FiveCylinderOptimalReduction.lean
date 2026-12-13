import MettapediaFourColor.FiveCylinderMinimum
import MettapediaFourColor.PolygonSupportMinimum

/-!
# Minimum number of simultaneous polygonal holes

The repeated row construction supplies the centres without an input
colouring. All smaller-map colours read back to the same field.
-/

namespace FourColor.FiveCylinderPalette
open CylinderDarts FiveCylinder FiveBandPalette
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open EulerianSphere PolygonHoleBatch SaturatedFourthColouring
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

theorem count (C : (G k).Coloring (Fin 4)) : (fourth _ C).card = weight (k := k) C := by
  classical
  simp [weight,unitCost,fourth]

theorem minimum (k : ℕ) :
    (fourth _ (optimal k)).card = (k+2)/2 + 2 ∧
    ∀ C : (G k).Coloring (Fin 4), (k+2)/2 + 2 ≤ (fourth _ C).card := by
  constructor
  · rw [count]
    exact optimum k
  intro C
  rw [count]
  exact lower_bound C

theorem necessary {n : ℕ} {hubs : Fin n → V k} (a : Admissible (R k) hubs)
    (p : Program (R k) (geometry k) hubs) (cancel : p.output.Cancel) :
    (k+2)/2 + 2 ≤ n :=
  PolygonSupportMinimum.lower_bound p.output a cancel (minimum k).2

theorem sharp (k : ℕ) :
    ∃ (n : ℕ) (hubs : Fin n → V k) (a : Admissible (R k) hubs)
      (p : Program (R k) (geometry k) hubs),
      p.output.Cancel ∧ n = (k+2)/2 + 2 ∧
      Finset.univ.image hubs = fourth _ (optimal k) ∧
      Fintype.card p.output.rotation.D + 6*n = Fintype.card (R k).D ∧
      Fintype.card p.output.rotation.D < Fintype.card (R k).D ∧
      ∃ C : (rotationPrimalGraph p.output.rotation).Coloring (Fin 3),
        ∀ x, p.output.reconstruct a C x = layout k x := by
  obtain ⟨eq,bound⟩ := minimum k
  obtain ⟨n,hubs,a,p,good,costEq,centres,C,agree⟩ :=
    PolygonSupportMinimum.realize (geometry k) (degrees k) (simple_at k) (optimal k)
      (fun F => eq.le.trans (bound F))
  have exactCount := costEq.trans eq
  exact ⟨n,hubs,a,p,good,exactCount,centres,p.output.darts,p.output.strict_darts (by omega),
    C,agree⟩

end
end FourColor.FiveCylinderPalette
