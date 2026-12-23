import MettapediaFourColor.LocalPortRegionCounts

/-!
# Simultaneously contracting arbitrary disk regions

Connectivity of each fibre and its complement suffices. Distinct
regions may touch along several edges. All those edges survive, and
any colouring of the resulting plane map colours the exact labelled
quotient. The proof uses no minimality hypothesis.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable


variable {V W : Type} [Fintype V] [DecidableEq V] [Finite W]
  {G : SimpleGraph V} [DecidableRel G.Adj] (R : Data G) (tri : Triangular R)
  (q : V → W) (sph : SphericalSixStarSupply.Sphere G R) (reg : Disks G q)
include sph reg

theorem faithful (e : Darts G q) :
    (carrier R tri q).Planar ∧ ∀ x y : Darts G q,
      (carrier R tri q).CNode x y ↔ q x.val.fst = q y.val.fst :=
  EulerFaithfulQuotient.planar_and_faithful_of_lower
    (carrier R tri q) (fun d => q d.val.fst) (label_node R tri q)
    (plain R tri q) (connected R tri q sph reg e) (onto q sph.connected reg)
    (balance R tri q sph reg)

theorem contract (e : G.Dart) (shrinks : q e.fst = q e.snd) :
    Hypermap.PlanarBridgelessPlainPrecubic (carrier R tri q).dual ∧
    Nat.card (Darts G q) < Nat.card G.Dart ∧
    (Hypermap.FourColorable (carrier R tri q).dual → Nonempty ((G.map q).Coloring Color)) := by
  obtain ⟨d,_⟩ := onto q sph.connected reg (q e.fst)
  have f := faithful R tri q sph reg d
  refine ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr f.1,(Hypermap.bridgeless_dual _).mpr
    (loopless _ _ _)⟩,(Hypermap.plain_dual _).mpr (plain _ _ _)⟩,dual_precubic _ _ _⟩,
    strict_darts q e shrinks,?_⟩
  rintro ⟨k,proper⟩
  exact ⟨QuotientDartColoring.coloring R tri q (onto q sph.connected reg)
    (fun x y h => (f.2 x y).mpr h) k ((Hypermap.coloring_dual_iff k).mp proper)⟩

end
end FourColor.Augment.Local.Port.Region
