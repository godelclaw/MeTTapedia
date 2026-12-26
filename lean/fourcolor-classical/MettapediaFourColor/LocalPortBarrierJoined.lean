import MettapediaFourColor.LocalPortBarrierAlternations

/-!
# Both central vertices stay inside the eight-vertex boundary

The central edge and the two boundary edges at either endpoint
exhaust its neighbours. There are at most six exits. In the counting
argument, changing sides at those two vertices saves eight darts.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {v : Fin 8 ↪ V} {R : V → V → V}

include g in
theorem Joined.shield (p : Joined K R v) : Apart K {v 0,v 4} (rimSet v)ᶜ := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i h t
    apply Finset.mem_compl.mp t
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> exact on_rim v _
  intro i j h t e
  apply Finset.mem_compl.mp t
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · rcases list_three g p.top.ij p.top.mi.symm p.bottom.lm.symm
        (v.injective.ne (by decide)) (v.injective.ne (by decide))
        (v.injective.ne (by decide)) j e with rfl|rfl|rfl <;> exact on_rim v _
  rcases list_three g p.bottom.ij p.bottom.mi.symm p.top.lm.symm
      (v.injective.ne (by decide)) (v.injective.ne (by decide))
      (v.injective.ne (by decide)) j e with rfl|rfl|rfl <;> exact on_rim v _

include sphere g in
theorem Joined.bare (internal : CubicDualInternallySixConnected K) (p : Joined K R v) :
    Covered K (rimSet v) := by
  have a := p.boundary
  have ring := a.left.ring a.right a.distinct
  have sub : ({v 0,v 4} : Finset V) ⊆ rimSet v := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨on_rim v _,on_rim v _⟩
  have cap := ring.bound g sub (p.shield g)
  rw [rim_card,Finset.card_pair p.bottom.mi.ne] at cap
  exact six_exits g sphere internal (rim_card v) cap (p.shield g)
    (edge_cost g p.bottom.mi).ge

include sphere g in
theorem octagon (m : K.Dart)
    (one : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 5)
    (two : ShortFaces.across D.toRotationSystem m = 5) :
    ∃ v : Fin 8 ↪ V, v 0 = m.snd ∧ v 4 = m.fst ∧ Joined K (around D) v := by
  obtain ⟨a,b,c,p⟩ := face_five D m one
  obtain ⟨d,e,f,q⟩ := face_five D m.symm two
  have inj := distinct_eight g (around_rho D sphere g) p q
  exact ⟨⟨_,inj⟩,rfl,rfl,p,q⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
