import MettapediaFourColor.LocalPortRegionExtract

/-!
# Following the two sides of a complementary circuit

A label constant across the matching has the same value at the
matched edges of two neighbours if their opposite faces agree.
The same conclusion holds when its jump across the connecting
edge is zero, even when the opposite faces differ.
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

/-- On each spare circuit the corners opposite the matched edges
are all the same face. No condition on the two marked circuits. -/
def Facial (D : Data K) (F : SimpleGraph V) (d : K.Dart) :=
  ∀ a b : K.Dart, F.Adj a.fst a.snd → F.Adj b.fst b.snd →
    ¬ Belt.either K F d.fst d.snd a.fst → (K \ F).Adj a.fst b.fst →
      tip D a = tip D b

include sphere g in
theorem on_edge (s : Flat D F p) (e : K.Adj i j) (m : F.Adj i k) (f : Local.Full K F)
    (z : Cap.side D p i j = Cap.side D p j i) :
    Cap.side D p i k = Cap.side D p i j := by
  have a := f.sub m
  have r := around_rho D sphere g
  obtain ⟨l,t,b⟩ := r.three g a
  rcases list_three g a (r.near a) (r.near (r.near a)) (r.away a).symm l.symm t.symm _ e
    with u|u|u
  · rw [u]
  · rw [u,turn D p a,s.same a m]
  change j = back (around D) i k at u
  rw [z,← turn D p e,u,b]

include sphere g in
theorem sides (s : Flat D F p) (f : Local.Full K F) (e : K.Adj i j)
    (a : F.Adj i k) (b : F.Adj j l)
    (same : (K \ F).Adj i j → loadAt D F p i = 0 ∨
      p (corner D i k (f.sub a)) = p (corner D j l (f.sub b))) :
    Cap.side D p i k = Cap.side D p j l := by
  by_cases m : F.Adj i j
  · rw [f.unique a m,f.unique b m.symm]
    exact s.same e m
  have t : (K \ F).Adj i j := ⟨e,m⟩
  rcases same t with z|q
  · rw [jump sphere g f s t,ink_zero] at z
    exact (on_edge sphere g s e a f z).trans z |>.trans (on_edge sphere g s e.symm b f z.symm).symm
  have r := carry sphere g f s t
  rw [corner_sum sphere g f s a,corner_sum sphere g f s b,q] at r
  exact add_right_cancel r

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
