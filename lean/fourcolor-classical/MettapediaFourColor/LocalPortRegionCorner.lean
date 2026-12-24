import MettapediaFourColor.LocalPortRegionMass

/-!
# The two face labels along a complementary loop

At the matching edge two corners of a cubic vertex have the
same label. The remaining corner is opposite the edge. The sum
of those two different positions gives the jump across either
edge of the complementary loop.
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

def corner (D : Data K) (i j : V) (e : K.Adj i j) :=
  left D ⟨(i,back (around D) i j),around_edge D (around_edge D e)⟩

theorem turn (D : Data K) (p : Face D → Ink) (e : K.Adj i j) :
    Cap.side D p i (around D i j) = Cap.side D p j i := by
  rw [Cap.side_val D p (around_edge D e),Cap.side_val D p e.symm,← around_dart D e]
  exact congrArg p (dartOrbitFace_phi_eq D.toRotationSystem ⟨(j,i),e.symm⟩)

theorem Flat.same (s : Flat D M p) (e : K.Adj i j) (h : M.Adj i j) :
    Cap.side D p i j = Cap.side D p j i := by
  rw [Cap.side_val D p e,Cap.side_val D p e.symm]
  exact s ⟨(i,j),e⟩ h

include sphere g in
theorem corner_sum (m : Local.Full K M) (s : Flat D M p) (h : M.Adj i j) :
    loadAt D M p i = Cap.side D p i j + p (corner D i j (m.sub h)) := by
  have e := m.sub h
  have r := around_rho D sphere g
  obtain ⟨l,t,_⟩ := r.three g e
  have a : ¬ M.Adj i (around D i j) := fun z => r.away e (m.unique z h)
  have b : ¬ M.Adj i (back (around D) i j) := fun z => l (m.unique z h)
  rw [triple g e (r.near e) (r.near (r.near e)) (r.away e).symm l.symm t.symm]
  have first : p (left D ⟨(i,around D i j),r.near e⟩) = Cap.side D p i j := by
    exact (Cap.side_val D p (r.near e)).symm.trans ((turn D p e).trans (s.same e h).symm)
  change (if M.Adj i j then (0 : Ink) else _) +
    ((if M.Adj i (around D i j) then (0 : Ink) else _) +
      (if M.Adj i (back (around D) i j) then (0 : Ink) else _)) = _
  rw [ite_eq_left h,ite_eq_right a,ite_eq_right b,zero_add,first]
  rfl

include sphere g in
theorem jump (m : Local.Full K M) (s : Flat D M p) (e : (K \ M).Adj i k) :
    loadAt D M p i = Cap.side D p i k + Cap.side D p k i := by
  obtain ⟨j,h⟩ := m.hit i
  have a := m.sub h
  have r := around_rho D sphere g
  obtain ⟨l,t,b⟩ := r.three g a
  have bc : K.Adj i (back (around D) i j) := r.near (r.near a)
  have read : p (corner D i j a) = Cap.side D p i (back (around D) i j) :=
    (Cap.side_val D p bc).symm
  rw [corner_sum sphere g m s h,read]
  have z : k ≠ j := fun r => e.2 (r.symm ▸ h)
  rcases ((list_three g a (r.near a) (r.near (r.near a)) (r.away a).symm l.symm t.symm _
    e.1).resolve_left z) with u|u
  · rw [u,← turn D p (r.near a),turn D p a,s.same a h]
    rfl
  change k = back (around D) i j at u
  rw [u,← turn D p bc,b,add_comm]

include sphere g in
theorem carry (m : Local.Full K M) (s : Flat D M p) (e : (K \ M).Adj i k) :
    loadAt D M p i = loadAt D M p k := by
  rw [jump sphere g m s e,jump sphere g m s e.symm,add_comm]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
