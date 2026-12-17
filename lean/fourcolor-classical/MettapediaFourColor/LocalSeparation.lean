import MettapediaFourColor.LocalCylinderMap
import MettapediaFourColor.LocalSixCut
import MettapediaFourColor.LocalMeridian
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry

/-!
# Strict locality depends on the initial matching

For each bound, a normalized spherical cubic map admits a rank-two
start defeating both strict width and strict radius. Two-edge slides
of radius one solve that same start. Every maximum-cut start on the
same graph admits a strict path with absolute bounds on both costs.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CubicSmallBoundaryCycle
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable

theorem regular (k : ℕ) : (graph k).IsRegularOfDegree 3 :=
  fun i => (degree_instance_independent i _ _).trans (cubic i)

theorem large (k : ℕ) : 20 ≤ Fintype.card (V k) := by simp [V]; omega

theorem geometry (k : ℕ) : Geometry (graph k) := by
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive
    (data k) (regular k) (six k).1 (lt_of_lt_of_le (by decide : 6 < 20) (large k))
  exact ⟨fun i => (degree_instance_independent i _ _).trans (cubic i),
    fun {a b d} => tri a b d,
    fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
    conn k,lt_of_lt_of_le (by decide : 10 < 20) (large k)⟩

theorem sphere (k : ℕ) : BridgelessSphericalCubicMapData (data k).toRotationSystem where
  spherical := {
    cubic := (data k).toRotationSystem_isCubic_iff.mpr
      (fun i => (degree_instance_independent i _ _).trans (cubic i))
    euler := by
      have u := (data k).toRotationSystem.card_darts_eq_twice_card_edges
      have v := (data k).toRotationSystem.card_darts_eq_three_times_card_vertices
        ((data k).toRotationSystem_isCubic_iff.mpr
      (fun i => (degree_instance_independent i _ _).trans (cubic i)))
      have c : Fintype.card (V k) = (2*k+4)*6 := by simp [V]
      rw [count_faces]
      omega }
  primalConnected := by
    rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    exact conn k
  vertexRotationCyclic := one_rotation k
  edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _ (two_sided k)

theorem separation (k : ℕ) :
    Nonempty (BridgelessSphericalCubicMapData (data k).toRotationSystem) ∧
    CubicDualInternallySixConnected (graph k) ∧ 20 ≤ Fintype.card (V k) ∧
    TaitColorable (graph k) ∧
    (∃ a : Actual (graph k), value a = 2 ∧
      (∀ b, value b = 0 →
        ¬ StrictPath (Width k) a b ∧ ¬ StrictPath (Radius (graph k) k) a b) ∧
      ∃ b, value b = 0 ∧ NeutralPath (Touching (graph k)) a b) ∧
    (∃ b : Actual (graph k), value b = 0 ∧
      (∃ p, Peak (graph k) p) ∧
      ∀ p (h : Peak (graph k) p), StrictPath (Both (graph k) 1032 6278)
        (now (base (h.stable (geometry k)))) b) := by
  refine ⟨⟨sphere k⟩,six k,large k,(rings k).colour (geometry k),
    ⟨now (legal k),(gap k).count_free,?_,slide_home k⟩,
    now (rings k).state,?_,peak_exists _,fun p h => (rings k).strict (geometry k) h⟩
  · intro b z
    obtain ⟨a,d⟩ := strict_lower (w := k) (r := k) z
    exact ⟨fun p => by have := a p; omega,fun p => by have := d p; omega⟩
  change rank (vertical (graph k) ht) = 0
  simp [rank,(rings k).finished]

end
end FourColor.Augment.Local.Barrel
