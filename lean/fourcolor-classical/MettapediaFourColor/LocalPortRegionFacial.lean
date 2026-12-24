import MettapediaFourColor.LocalPortRegionPetal

/-!
# Facial spare circuits permit simultaneous saturation

Mark any unpinned region. At the two marked vertices all three
incident faces are unmarked. The jump vanishes around both
marked circuits. On spare circuits it is the common opposite
corner that allows the same propagation. Connectivity now
shows that no matching edge touches the marked region.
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
namespace Bank
variable {d : K.Dart} {B E J : Face D → F2} {u v : Face D} {N : SimpleGraph V}

include sphere g in
theorem Facial.separate (fac : Facial D F d) (f : Local.Full K F) (m : F.Adj d.fst d.snd) :
    Separate D F d := by
  apply Separate.of_edges
  intro e b
  by_contra miss
  let p := tag D F (left D e)
  have s : Flat D F p := tag_flat _
  have low {v} (h : PinnedAt D F d v) : p v = 0 :=
    ite_eq_right (fun k => miss (h.along (Reachable.symm k)))
  have root : Cap.side D p d.fst d.snd = 0 := by
    rw [Cap.side_val D p d.adj]
    exact low (.inl (.refl _))
  have start : loadAt D F p d.fst = 0 := by
    rw [corner_sum sphere g f s m,root,zero_add]
    exact low (.inr (.inl (.refl _)))
  have stop : loadAt D F p d.snd = 0 := by
    rw [corner_sum sphere g f s m.symm,← s.same d.adj m,root,zero_add]
    exact low (.inr (.inr (.refl _)))
  have step {i j k l} (t : K.Adj i j) (a : F.Adj i k) (c : F.Adj j l) :
      Cap.side D p i k = Cap.side D p j l := by
    apply sides sphere g s f t a c
    intro w
    by_cases q : Belt.either K F d.fst d.snd i
    · left
      rcases q with u|u
      · exact (s.transport sphere g f u).symm.trans start
      exact (s.transport sphere g f u).symm.trans stop
    right
    exact congrArg p (fac ⟨(i,k),f.sub a⟩ ⟨(j,l),f.sub c⟩ a c q w)
  have flat {i} (h : K.Reachable d.fst i) : ∀ j, F.Adj i j → Cap.side D p i j = 0 := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl =>
      intro j a
      rw [f.unique a m,root]
    | @tail x y _ a ih =>
      intro j c
      obtain ⟨k,t⟩ := f.hit x
      exact (step a t c).symm.trans (ih _ t)
  have h := flat (g.conn.preconnected _ e.fst) _ b
  rw [Cap.side_val D p e.adj] at h
  change tag D F (left D e) (left D e) = 0 at h
  rw [tag,ite_eq_left (Reachable.refl _)] at h
  exact (by decide : ((0,1) : Ink) ≠ 0) h

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
