import MettapediaFourColor.LocalPortLabelCapped

/-!
# Strict gain without the induction hypothesis

Taking differences on the original dual gives a conserved nowhere
zero field. Both phases use the very same field. In particular the
result produces strict gain from any of the narrow states.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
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


open Junction.Opposite

include sphere g in
theorem sound (col : paintable (LowFaces.dualGraph D)) :
    ∃ w, Phase.Sound G w ∧ ∀ k, Boundary G k 0 →
      Phase.Layer G stepBit k (combine k w) ∧ Phase.Layer G unitBit (combine k w) w := by
  obtain ⟨p,h⟩ := col
  let w := Clock.diff (Cap.side D p)
  have ok : Phase.Sound G w := by
    refine ⟨Dual.conservation D sphere g _,?_⟩
    intro i j e
    let l : G.Dart := ⟨(i,j),e⟩
    unfold w
    rw [show s(i, j) = l.edge from rfl,Dual.diff_at,ne_eq,ink_zero]
    exact h (SideBit.link sphere l)
  exact ⟨_,ok,fun _ z => two_changes z ok.1⟩

include sphere g in
theorem gain (state : Narrow G r W) (layers : Layers (LowFaces.dualGraph D)) :
    ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := sound sphere g layers.colour
  exact sound_gain g state w

include sphere g in
theorem gain_at (state : Narrow G r W)
    (test : Rim (LowFaces.dualGraph D) A ∨ Fork (LowFaces.dualGraph D) A)
    (base : Capped (coarse (LowFaces.dualGraph D) A)) :
    ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := sound sphere g (descend test base.colour)
  exact sound_gain g state w

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
