import MettapediaFourColor.CylinderAntiprismBridge
import MettapediaFourColor.FiveCylinderReduction
import MettapediaFourColor.PolygonColourNormalForm

/-!
# Every row length of the five-column capped cylinder

Even row counts fold to the independently coloured antiprism. Odd row
counts use the existing native mixed-hole reduction. Thus neither row
parity assumes a colouring of the input map. Polygon normalization then
produces one smaller even sphere and complete shared reconstruction.
-/
namespace FourColor.FiveCylinder
open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceDualConnectedness PolygonHoleBatch

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem all_rows_colourable (k : ℕ) : (rotationPrimalGraph (R k)).Colorable 4 := by
  rcases Nat.even_or_odd k with ⟨n,equal⟩ | ⟨n,equal⟩
  · have same : k = 2*n := by omega
    rw [same]
    simpa only [R,cycle,CyclicBandNativeFold.primal] using
      CylinderAntiprismBridge.even_rows_four_colourable 0 n
  · have same : k = 2*n+1 := by omega
    rw [same]
    exact four_colourable n

theorem simple_at (k : ℕ) (v : CylinderDarts.Vertex k Column) :
    TriangularFlip.SimpleAt (R k) v := by
  intro a b ha hb target
  apply CylinderDarts.source_pair_injective k cycle no_fixed no_two
  exact Prod.ext (ha.trans hb.symm) target

theorem all_rows_polygon_reduction (k : ℕ) :
    ∃ (n : ℕ) (hubs : Fin n → CylinderDarts.Vertex k Column)
      (_admitted : Admissible (R k) hubs) (p : Program (R k) (geometry k) hubs),
      ∃ C : (rotationPrimalGraph p.output.rotation).Coloring (Fin 3),
      ∃ original : (rotationPrimalGraph (R k)).Coloring (Fin 4),
        p.output.Cancel ∧ 0 < n ∧
        Fintype.card p.output.rotation.D + 6*n = Fintype.card (R k).D ∧
        Fintype.card p.output.rotation.D < Fintype.card (R k).D ∧
        (∀ x : p.output.Vertex, original (p.output.retained x).val = (C x).castSucc) ∧
        ∀ i, original (hubs i) = 3 := by
  obtain ⟨n,hubs,admitted,p,cancel⟩ := PolygonColourNormalForm.supplied
    (R k) (geometry k) (degrees k) (simple_at k) (all_rows_colourable k)
  have positive : 0 < n := by
    apply PolygonColourNormalForm.nonempty_of_odd (R k) (geometry k) p cancel
    refine ⟨.inr false,?_⟩
    rw [CylinderDarts.degree_pole]
    decide
  have even : EvenDegrees p.output.rotation := by
    intro x
    apply Nat.even_iff.mpr
    rw [p.output.parity]
    exact cancel _ (p.output.retained x).property
  obtain ⟨C⟩ := EulerianColouring.three_colourable _ p.output.geometry even
  exact ⟨n,hubs,admitted,p,C,p.output.reconstruct admitted C,cancel,positive,
    p.output.darts,p.output.strict_darts positive,
    p.output.reconstruct_kept admitted C,p.output.reconstruct_removed admitted C⟩

end
end FourColor.FiveCylinder
