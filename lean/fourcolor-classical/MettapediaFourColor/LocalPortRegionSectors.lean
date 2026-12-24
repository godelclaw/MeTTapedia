import MettapediaFourColor.LocalPortRegionSmall

/-!
# The face opposite the spokes

The potential of a complementary circuit changes across its edges.
Suppose the matching spokes all point to the side of the mark.
The other sector is then unique at every circuit vertex. An arbitrary
observation constant around each face is transported without loss along
these unique sectors.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : V → V → Ink} {m : V} {R : V → V → V}

variable {w : V → V → Ink}

def Uniform (K F : SimpleGraph V) (x y : V) (d : V → V → Ink) :=
  ∀ ⦃i j⦄, (K \ F).Reachable x i → F.Adj i j → d i j = d x y

omit [DecidableEq V] in
include g in
theorem unique_sector (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (f : Local.Full K F) (a : Uniform K F x y d) (path : (K \ F).Reachable x i)
    (e : K.Adj i j) (b : d i j ≠ d x y) (m : F.Adj i k) : j = Local.back R i k := by
  have u := f.sub m
  have v := r.near u
  have t := r.three g u
  have l := a path m
  have h : d i (R i k) = d x y := by
    rw [s.glue u,← l,← ink_zero,s.edge u.symm,Cap.wall_val u.symm]
    simp [inkOff,m.symm]
  rcases list_three g u v (r.near v) (r.away u).symm t.1.symm t.2.1.symm j e with rfl|rfl|p
  · exact (b l).elim
  · exact (b h).elim
  exact p

omit [DecidableEq V] in
include g in
theorem transport (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (f : Local.Full K F) (a : Uniform K F x y d) (xy : F.Adj x y)
    (glue : ∀ ⦃i j⦄, K.Adj i j → w i (R i j) = w j i)
    (path : (K \ F).Reachable x i) :
    ∃ j, K.Adj i j ∧ d i j ≠ d x y ∧ w i j = w x (Local.back R x y) := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl =>
    exact ⟨_,r.near (r.near (f.sub xy)),Cap.corner_start g r s f xy,rfl⟩
  | @tail u v walk e ih =>
    obtain ⟨k,b,q,h⟩ := ih
    obtain ⟨l,m⟩ := f.hit u
    have z := (reachable_iff_reflTransGen _ _).mpr walk
    have transfer (j : V) (t : K.Adj u j) (v : d u j ≠ d x y) :
        w u j = w x (Local.back R x y) := by
      rwa [(unique_sector g r s f a z t v m).trans (unique_sector g r s f a z b q m).symm]
    by_cases c : d v u = d x y
    · have off : d u v ≠ d x y := by
        intro p
        have jump : Cap.wall K F x s(u,v) ≠ 0 := by
          rw [Cap.wall_val e.1,ite_eq_left z,inkOff,ite_eq_right
            (show s(u,v) ∉ F.edgeSet from e.2)]
          decide +kernel
        exact jump ((s.edge e.1).symm.trans ((ink_zero _ _).mpr (p.trans c.symm)))
      exact ⟨_,r.near e.1.symm,by rw [s.glue e.1.symm]; exact off,
        (glue e.1.symm).trans (transfer _ e.1 off)⟩
    exact ⟨_,e.1.symm,c,(glue e.1).symm.trans
      (transfer _ (r.near e.1) (by rwa [s.glue e.1]))⟩

omit [DecidableEq V] in
include g in
theorem avoid (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (t : Sides K R (Cap.wall K H x) w)
    (p : Partner K F H x y) (a : Uniform K F x y d) (apart : ¬ (K \ H).Reachable x y) :
    ∀ i, (K \ F).Reachable x i → ¬ (K \ H).Reachable y i := by
  intro i e h
  obtain ⟨j,l,_,q⟩ := transport g r s p.first a p.mark.1 (w := w) (fun _ _ edge => t.glue edge) e
  exact Cap.corner_start g r t p.second p.mark.2
    (q.symm.trans (Cap.off_side g r p.second t p.edge apart h l))

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
