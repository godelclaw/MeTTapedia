import MettapediaFourColor.LocalPortSideFlip

/-!
# Exact partial assignments

Assume only pentagons are left out. A proposed assignment of
the first palette extends with the second palette exactly when
it is proper and meets all primal vertices. The same assigned
colours are kept in the output.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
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

variable {A : Face D → Prop} {a : Face D → F2}

include sphere g in
theorem alternating (five : CyclicallyFiveEdgeConnected G) (seed : Seed D A a) :
    Alternating (rest (dualGraph D) A) (tag D a) := by
  refine ⟨fun _ _ h => symmetry sphere g five h.1,?_⟩
  intro i j k e f eq
  have rev := (symmetry (a := a) sphere g five e.1).symm.trans eq
  obtain ⟨_,l,_,s,t⟩ := e.1.symm
  obtain ⟨_,m,_,u,w⟩ := f.1
  have same := (reads (a := a) sphere g five l).symm.trans
    ((show tag D a (left D l) (outer D l) = tag D a (left D m) (outer D m) by
      rwa [s,t,u,w]).trans (reads sphere g five m))
  have back := turn_back sphere g seed (by rw [s]; exact e.2.2)
    (by rw [t]; exact e.2.1) (u.trans s.symm) (by rw [w]; exact f.2.2) same
  exact t.symm.trans ((congrArg (outer D) back.symm).trans w)

include sphere g in
theorem extend (five : CyclicallyFiveEdgeConnected G) (seed : Seed D A a) :
    ∃ c, whole D (paint A a c) := by
  obtain ⟨c,ok⟩ := join seed.proper (alternating sphere g five seed)
  exact ⟨c,fun l => ok (link sphere l)⟩

include sphere g in
theorem seed_iff (five : CyclicallyFiveEdgeConnected G)
    (low : ∀ i, ¬A i → small D i) : Seed D A a ↔ ∃ c, whole D (paint A a c) := by
  refine ⟨extend sphere g five,?_⟩
  rintro ⟨c,ok⟩
  have valid : Vertex.Proper (dualGraph D) (paint A a c) := by
    rintro _ _ ⟨_,l,_,rfl,rfl⟩
    exact ok l
  have diff {i j} (e : (dualGraph D).Adj i j) (u : ¬A i) (v : ¬A j) :
      c i ≠ c j := fun eq => valid e (by simp [paint,u,v,eq])
  refine ⟨low,?_,?_⟩
  · intro l u v
    by_contra w
    have h := link sphere (advance D l)
    rw [advance_left] at h
    exact (show ∀ x y z : F2, x ≠ y → x ≠ z → y ≠ z → False by decide +kernel)
      _ _ _ (diff (link sphere l) u v) (diff h u w) (diff (consecutive sphere g l) v w)
  intro i j e u v eq
  exact valid e (by simp [paint,u,v,eq])

include sphere g in
theorem gain (five : CyclicallyFiveEdgeConnected G) (seed : Seed D A a)
    (state : Narrow G r W) : ∃ r', Better G r r' := by
  obtain ⟨_,ok⟩ := extend sphere g five seed
  exact gain_of_tait g state (Chamber.colour sphere g ok)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
