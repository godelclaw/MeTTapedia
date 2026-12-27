import MettapediaFourColor.LocalPortResidueCover
import MettapediaFourColor.LocalPortResidueGain

/-!
# A native geometric supply criterion and the remaining obstruction

Use the physical embedding to cover the last demands. On failure
every live residual after the stated reductions contains at least
seven projectively different constraints with no two-position move.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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


open Junction.Opposite SphericalTurns



variable {T B : Finset (sphereDual sphere).D}
  {U : Submodule K ((sphereDual sphere).D → K)}

include sphere g in
theorem gain_six (state : Narrow G r W) (a : Apart (sphereDual sphere) A)
    (t : Tighten (demands (sphereDual sphere) A) (space (sphereDual sphere) A) U)
    (s : Stable U (demands (sphereDual sphere) A))
    (steps : Schedule U (demands (sphereDual sphere) A) T)
    (cover : Cover (sphereDual sphere) A T B) (few : B.card ≤ 6) (l : Live U B) :
    ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := field sphere g a (cover.works few t s steps l)
  exact sound_gain g state w

include sphere g in
theorem remaining (state : Narrow G r W) (fail : ¬ ∃ q, Better G r q)
    (a : Apart (sphereDual sphere) A)
    (t : Tighten (demands (sphereDual sphere) A) (space (sphereDual sphere) A) U)
    (s : Stable U (demands (sphereDual sphere) A))
    (steps : Schedule U (demands (sphereDual sphere) A) T) (l : Live U T) :
    ∃ S ⊆ T, 7 ≤ S.card ∧ Block U S ∧ Cap U S ∧ ¬ PairMove U S := by
  apply obstruction t s steps _ l
  intro ok
  obtain ⟨_,w,_⟩ := field sphere g a ok
  exact fail (sound_gain g state w)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
