import MettapediaFourColor.LocalPortIslandDegree

/-!
# An incidence test on the uncoloured sphere

The large faces and the triangles left after reserving a colour
form a single induced graph. Neither a colouring of this graph nor
a prescription on an exterior is part of the test.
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

namespace Islands

open Junction.Opposite EndPiece

abbrev remain (D : Data G) (A : Face D → Prop) := EndPiece.residual D A
abbrev core (D : Data G) (A : Face D → Prop) := inside (remain D A) (selected D A)

structure Check (D : Data G) (A : Face D → Prop) : Prop where
  free : Independent D A
  unique : ∀ ⦃v i j⦄, ¬ selected D A v → selected D A i → selected D A j →
    (remain D A).Adj v i → (remain D A).Adj v j → i = j
  contacts : Contacts (remain D A) (selected D A)
  degree : ∀ i, (core D A).degree i ≤ 3
  no_four : (core D A).CliqueFree 4

include sphere g in
theorem test (five : CyclicallyFiveEdgeConnected G) (ch : Check D A) :
    Test (remain D A) (selected D A) := by
  refine ⟨⟨?_,?_,ch.unique⟩,ch.contacts,ch.degree,ch.no_four⟩
  · intro i j k ij ik jk
    exact .inr ⟨j,k,ij,ik,jk⟩
  intro i j k l ij jk kl li d e
  rcases EndPiece.diagonal sphere g five ij.1 jk.1 kl.1 li.1 d e with h|h
  · exact .inl ⟨h,ij.2.1,jk.2.2⟩
  exact .inr ⟨h,jk.2.1,kl.2.2⟩

include sphere in
theorem restore_all (free : Independent D A) (c : (remain D A).Coloring (Fin 3)) :
    whole D (Junction.Opposite.restore A c) := by
  intro l
  have adj := link (D := D) sphere l
  unfold Junction.Opposite.restore
  split_ifs with h k k
  · exact (free adj h k).elim
  · exact (avoids_zero _).symm
  · exact avoids_zero _
  exact fun eq => c.valid (show (remain D A).Adj (left D l) (outer D l) from
    ⟨adj,h,k⟩) (distinct _ _ eq)

include sphere g in
theorem keep (five : CyclicallyFiveEdgeConnected G) (ch : Check D A)
    (t : (core D A).Coloring (Fin 3)) :
    ∃ c : (remain D A).Coloring (Fin 3), (∀ i, selected D A i → c i = t i) ∧
      whole D (Junction.Opposite.restore A c) := by
  have h := test sphere g five ch
  obtain ⟨c,m⟩ := any_colours (t := t) h.toShape (automatic_degree sphere g ch.free) ch.contacts
    (fun _ _ i j e => t.valid ⟨e,not_not.mpr i,not_not.mpr j⟩)
  exact ⟨c,m,restore_all sphere ch.free c⟩

include sphere g in
theorem full_field (five : CyclicallyFiveEdgeConnected G) (ch : Check D A) :
    ∃ w, Phase.Sound G w ∧ ∀ k, Boundary G k 0 →
      Phase.Layer G stepBit k (combine k w) ∧ Phase.Layer G unitBit (combine k w) w := by
  obtain ⟨c⟩ := supplied (test sphere g five ch) (automatic_degree sphere g ch.free)
  have good := restore_all sphere ch.free c
  let w := Clock.diff (Cap.side D (Junction.Opposite.restore A c))
  have ok : Phase.Sound G w := by
    refine ⟨Dual.conservation D sphere g _,?_⟩
    intro i j e
    let l : G.Dart := ⟨(i,j),e⟩
    unfold w
    rw [show s(i, j) = l.edge from rfl,Dual.diff_at,ne_eq,ink_zero]
    exact good l
  exact ⟨_,ok,fun _ z => two_changes z ok.1⟩

include sphere g in
theorem gain (five : CyclicallyFiveEdgeConnected G) (state : Narrow G r W)
    (ch : Check D A) : ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := full_field sphere g five ch
  exact sound_gain g state w

end Islands


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
