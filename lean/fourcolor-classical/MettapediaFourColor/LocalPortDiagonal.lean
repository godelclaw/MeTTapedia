import MettapediaFourColor.LocalPortPath

/-!
# The two diagonals

Seen from the two ends of the gap the cyclic orders are reversed.
The two pairs in side order are uw, wv and uz, zv. Their respective
sums are both u+v. All four entries agree exactly when both diagonals
have equal-coloured ends. Only the original diagonal is to be restored.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x y i j : V} {f : Sym2 V → Ink} {p : Face D → Ink}

theorem Reads.sides (b : Reads D x y p f) :
    Sides G (around D) (complete G x y f) (Cap.side D p) := by
  constructor
  · intro j k e
    rw [Cap.side_val D _ (around_edge D e),Cap.side_val D _ e.symm,← around_dart D e]
    exact congrArg p (dartOrbitFace_phi_eq D.toRotationSystem ⟨(k,j),e.symm⟩)
  intro j k e
  rw [Cap.side_val D _ e,Cap.side_val D _ e.symm]
  exact b ⟨(j,k),e⟩

private theorem next_pair {R : V → V → V} {d : V → V → Ink}
    (g : Geometry G) (r : Rho G R) (s : Sides G R (complete G x y f) d) (ij : G.Adj i j)
    (e : s(i, j) = s(x, y)) :
    f s(i,back R i j) = d i j + d i (back R i j) ∧
    f s(i,R i j) = d i (back R i j) + d j i := by
  obtain ⟨u,_,t⟩ := r.three g ij
  have ne (v) (nv : v ≠ j) : s(i, v) ≠ s(x, y) := by
    rw [← e]
    simpa [ij.ne] using nv
  have one := s.edge (r.near (r.near ij))
  have two := s.edge (r.near ij)
  change _ + d (back R i j) i = complete G x y f s(i,back R i j) at one
  rw [← s.glue (j := back R i j) (r.near (r.near ij)),complete,Pi.add_apply,pulse,
    ite_eq_right (ne _ u),add_zero] at one
  rw [← s.glue (r.near ij),s.glue ij,complete,Pi.add_apply,pulse,
      ite_eq_right (ne _ (r.away ij)),add_zero] at two
  unfold back at *
  rw [t] at one
  exact ⟨one.symm.trans (add_comm _ _),two.symm.trans (add_comm _ _)⟩

include sphere in
theorem arms_read (g : Geometry G) (o : Opened G x y f) (b : Reads D x y p f) :
    let d := Cap.side D p
    let R := around D
    let u := d x y
    let v := d y x
    let w := d x (back R x y)
    let z := d y (back R y x)
    f s(x,back R x y) = u + w ∧ f s(x,R x y) = w + v ∧
    f s(y,R y x) = u + z ∧ f s(y,back R y x) = z + v := by
  have r := around_rho D sphere g
  obtain ⟨a,c⟩ := next_pair g r b.sides o.edge rfl
  obtain ⟨e,h⟩ := next_pair g r b.sides o.edge.symm (Sym2.eq_swap ..)
  exact ⟨a,c,h.trans (add_comm ..),e.trans (add_comm ..)⟩

include sphere in
theorem uniform_iff (g : Geometry G) (o : Opened G x y f) (b : Reads D x y p f) :
    let d := Cap.side D p
    let R := around D
    (∃ a, EqualArms G x y f a) ↔
      d x y = d y x ∧ d x (back R x y) = d y (back R y x) := by
  intro d R
  have first : d x y = d y x ↔ Single G x y f := by
    rw [show d x y = _ from Cap.side_val D p o.edge,
      show d y x = _ from Cap.side_val D p o.edge.symm]
    exact b.stalled o g
  have r := around_rho D sphere g
  obtain ⟨a,_,c,_⟩ := arms_read sphere g o b
  have xu := r.near (r.near o.edge)
  have yu := (r.three g o.edge).1
  have yv := r.near o.edge.symm
  have xv := r.away o.edge.symm
  constructor
  · rintro ⟨t,s⟩
    exact ⟨first.mpr s.toSingle, add_left_cancel
      ((a.symm.trans (s.left _ xu yu)).trans ((s.right _ yv xv).symm.trans c))⟩
  rintro ⟨e,h⟩
  have s := first.mp e
  have eq : f s(x,back R x y) = f s(y,R y x) :=
    a.trans ((congrArg (d x y + ·) h).trans c.symm)
  exact ⟨_,s,s.arm xu yu,fun _ e n => s.same g e n xu yu,
    fun _ e n => (s.swap.same g e n yv xv).trans eq.symm⟩

end
end FourColor.Augment.Local.Port.Dual
