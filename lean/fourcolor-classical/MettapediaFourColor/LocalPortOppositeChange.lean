import MettapediaFourColor.LocalPortOppositeBlock

/-!
# Changing the matching rather than shrinking its zero set

First install the new first coordinate throughout the sphere,
then the second. The first field can have new zeros. Both
steps preserve conservation on every cubic vertex.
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

def combine (f h : Sym2 V → Ink) : Sym2 V → Ink := fun e => ((h e).1,(f e).2)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_changes (z : Boundary G f 0) (w : Boundary G h 0) :
    Phase.Layer G stepBit f (combine f h) ∧ Phase.Layer G unitBit (combine f h) h := by
  refine ⟨⟨?_,?_⟩,w,?_⟩
  · intro i j k l ij ik il jk jl kl
    have first := congrArg Prod.fst (w i j k l ij ik il jk jl kl)
    have second := congrArg Prod.snd (z i j k l ij ik il jk jl kl)
    exact Prod.ext first second
  · intro i j _
    exact (show ∀ x y : Ink, Phase.Bit stepBit (x+(y.1,x.2)) by
      unfold Phase.Bit
      decide +kernel) (f s(i, j)) (h s(i, j))
  intro i j _
  exact (show ∀ x y : Ink, Phase.Bit unitBit ((y.1,x.2)+y) by
    unfold Phase.Bit
    decide +kernel) (f s(i, j)) (h s(i, j))

include sphere g in
theorem restore_field (s : Cover D A) (b : (rest (dualGraph D) A).Coloring (Fin 3)) :
    Phase.Sound G (Clock.diff (Cap.side D (restore A b))) := by
  refine ⟨Dual.conservation D sphere g _,?_⟩
  intro i j e
  let m : G.Dart := ⟨(i,j),e⟩
  rw [show s(i, j) = m.edge from rfl,Dual.diff_at,ne_eq,ink_zero]
  exact complete sphere s b m

include sphere g in
theorem change_matching (five : CyclicallyFiveEdgeConnected G)
    (s : Cover D A) (small : ShortRest D A) (odd : ¬ Even (Dual.rim D x).card) :
    ∃ h, Phase.Sound G h ∧ ¬ HoldsMatching (G := G) (middle D A) h ∧
      ∀ f, Boundary G f 0 →
        Phase.Layer G stepBit f (combine f h) ∧ Phase.Layer G unitBit (combine f h) h := by
  obtain ⟨b⟩ := colour_rest sphere g five s small
  have w := restore_field sphere g s b
  refine ⟨_,w,?_,fun _ z => two_changes z w.1⟩
  intro old
  obtain ⟨l,_,zero⟩ := unavoidable sphere g s odd w.1 old
  exact w.2 (spoke D l).adj zero

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
