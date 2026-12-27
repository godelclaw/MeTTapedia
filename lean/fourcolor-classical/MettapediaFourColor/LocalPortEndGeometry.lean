import MettapediaFourColor.LocalPortEndSquare

/-!
# Large unmarked faces as precoloured vertices

Cycles of length three and four are absent from the remaining graph.
The positions of the large unmarked faces can now be checked using
only incidences and lengths on the original sphere.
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

namespace EndPiece

open Junction.Opposite

abbrev residual (D : Data G) (A : Face D → Prop) := rest (dualGraph D) A

def large (D : Data G) (A : Face D → Prop) (i : Face D) :=
  ¬ A i ∧ 8 ≤ (Dual.rim D i).card

include sphere g in
theorem no_short (five : CyclicallyFiveEdgeConnected G) (s : Cover D A) :
    ShortFree (residual D A) := by
  refine ⟨fun _ _ _ a b c => no_triangle sphere g five s a b c,?_⟩
  intro i j k l ij jk kl li d e
  rcases diagonal sphere g five ij.1 jk.1 kl.1 li.1 d e with h|h
  · exact no_triangle sphere g five s ij ⟨h,ij.2.1,jk.2.2⟩ jk
  exact no_triangle sphere g five s jk ⟨h,jk.2.1,kl.2.2⟩ kl

theorem small_elsewhere (s : Cover D A) : Small (residual D A) (large D A) := by
  intro i h
  by_cases u : A i
  · have eq : (residual D A).neighborFinset i = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ m =>
        ((mem_neighborFinset _ _ _).mp m).2.1 u
    rw [← card_neighborFinset_eq_degree,eq,Finset.card_empty]
    decide
  have sm : ¬ 8 ≤ (Dual.rim D i).card := fun v => h ⟨u,v⟩
  have b := residual_degree s u
  change (rest (dualGraph D) A).degree i ≤ 3
  omega

include sphere g in
theorem arbitrary (five : CyclicallyFiveEdgeConnected G) (s : Cover D A)
    {t : Face D → Fin 3} (p : Pins (residual D A) (large D A) t)
    (test : ∀ ⦃i j k v w l⦄, Triple (residual D A) (large D A) i j k v w l →
      t i = t j → t j ≠ t k) : TaitColorable G := by
  obtain ⟨q,_⟩ := fill_pins (small_elsewhere s) (no_short sphere g five s) p test
  exact Chamber.colour sphere g (Junction.Opposite.complete sphere s q)

include sphere g in
theorem up_to_two (five : CyclicallyFiveEdgeConnected G) (s : Cover D A)
    (few : (pins (large D A)).card ≤ 2) :
    ∃ h, Phase.Sound G h ∧ ¬ HoldsMatching (G := G) (middle D A) h ∧
      ∀ f, Boundary G f 0 →
        Phase.Layer G stepBit f (combine f h) ∧ Phase.Layer G unitBit (combine f h) h := by
  obtain ⟨q⟩ := pair_colour (small_elsewhere s) (no_short sphere g five s) few
  have w := restore_field sphere g s q
  refine ⟨_,w,?_,fun _ z => two_changes z w.1⟩
  intro old
  obtain ⟨_,odd⟩ := some_odd sphere g
  obtain ⟨l,_,zero⟩ := unavoidable sphere g s odd w.1 old
  exact w.2 (spoke D l).adj zero

end EndPiece


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
