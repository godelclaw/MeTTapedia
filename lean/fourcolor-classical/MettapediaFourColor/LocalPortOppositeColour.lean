import MettapediaFourColor.LocalPortOppositeTriangle

/-!
# Colour the complementary faces together

Only unselected faces need a degree bound. With length at most
seven they have degree at most three in the remaining graph.
Use the subcubic Brooks theorem in the Zając development.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

def ShortRest (D : Data G) (A : Face D → Prop) :=
  ∀ x, ¬ A x → (Dual.rim D x).card ≤ 7

theorem subcubic (s : Cover D A) (small : ShortRest D A) (x : Face D) :
    (rest (dualGraph D) A).degree x ≤ 3 := by
  by_cases w : A x
  · have eq : (rest (dualGraph D) A).neighborFinset x = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ h => ((mem_neighborFinset _ _ _).mp h).2.1 w
    rw [← card_neighborFinset_eq_degree,eq,Finset.card_empty]
    decide
  have t := (residual_degree s w).trans (small x w)
  omega

include sphere g in
theorem colour_rest (five : CyclicallyFiveEdgeConnected G)
    (s : Cover D A) (small : ShortRest D A) : (rest (dualGraph D) A).Colorable 3 :=
  Mettapedia.GraphTheory.SubcubicThreeColouring.colourable (rest (dualGraph D) A)
    (fun x => (degree_instance_independent (G := rest (dualGraph D) A) x _ _).trans_le
      (subcubic s small x)) (no_clique sphere g five s)

def restore (A : Face D → Prop) (b : (rest (dualGraph D) A).Coloring (Fin 3)) (x : Face D) :=
  if A x then 0 else LowFaces.palette (b x)

include sphere in
theorem complete (s : Cover D A) (b : (rest (dualGraph D) A).Coloring (Fin 3)) :
    whole D (restore A b) := by
  intro l
  unfold restore
  split_ifs with h k k
  · have w := s l
    unfold one uniqueOf at w
    tauto
  · exact (avoids_zero _).symm
  · exact avoids_zero _
  exact fun eq => b.valid (show (rest (dualGraph D) A).Adj (left D l) (outer D l) from
    ⟨link sphere l,h,k⟩) (LowFaces.distinct _ _ eq)

include sphere g in
theorem from_cover (five : CyclicallyFiveEdgeConnected G)
    (s : Cover D A) (small : ShortRest D A) : TaitColorable G := by
  obtain ⟨b⟩ := colour_rest sphere g five s small
  exact Chamber.colour sphere g (complete sphere s b)

include sphere g in
theorem from_contact (five : CyclicallyFiveEdgeConnected G)
    (small : ∀ x, (Dual.rim D x).card ≤ 7)
    (off : ¬ (jumps D).Reachable (left D m) (outer D m)) :
    TaitColorable G := by
  obtain ⟨A,s⟩ := from_jump sphere g off
  exact from_cover sphere g five s (fun x _ => small x)

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
