import MettapediaFourColor.LocalPortRegionSelect

/-!
# Changing the opening clears old tests together

At any edge off the old matching, either partner at the new
opening meets every demand missed by the old matching. This holds
simultaneously for all old matchings omitting that edge. One can
also specify one arbitrary additional demand.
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
variable {d : K.Dart} {q : Face D → Ink}

include sphere g in
/-- The two other sides of the triangle at the first endpoint. -/
theorem sides_at (d : K.Dart) :
    ∃ a b : K.Dart, a.fst = d.fst ∧ b.fst = d.fst ∧
      (∀ j, K.Adj d.fst j → j = d.snd ∨ j = a.snd ∨ j = b.snd) ∧
      left D a = outer D d ∧ outer D a = corner D d.fst d.snd d.adj ∧
      left D b = corner D d.fst d.snd d.adj ∧ outer D b = left D d := by
  let i := d.fst
  let j := d.snd
  have e : K.Adj i j := d.adj
  have r := around_rho D sphere g
  have t := r.three g e
  have u := r.near e
  have v := r.near u
  refine ⟨⟨(i,around D i j),u⟩,⟨(i,back (around D) i j),v⟩,rfl,rfl,
    list_three g e u v (r.away e).symm t.1.symm t.2.1.symm,
    rotated D e,(rotated D u).symm,rfl,?_⟩
  exact (rotated D v).symm.trans
    (congrArg (left D) (Dart.ext _ _ (Prod.ext rfl t.2.2)))

include sphere g in
theorem Flat.third (s : Flat D M p) (m : Local.Full K M)
    (away : ¬ M.Adj d.fst d.snd) (eq : p (left D d) = p (outer D d)) :
    p (corner D d.fst d.snd d.adj) = p (left D d) := by
  obtain ⟨a,b,u,v,tri,r,l,h,k⟩ := sides_at sphere g d
  obtain ⟨j,e⟩ := m.hit d.fst
  rcases tri j (m.sub e) with y|y|y
  · exact (away (y ▸ e)).elim
  · have c : M.Adj a.fst a.snd := by rw [u,← y]; exact e
    rw [← l,eq,← r]
    exact (s a c).symm
  have c : M.Adj b.fst b.snd := by rw [v,← y]; exact e
  rw [← h,← k]
  exact s b c

include sphere g in
theorem Exceptional.required (e : Exceptional D d p) (m : Local.Full K M) (s : Flat D M p) :
    M.Adj d.fst d.snd := by
  by_contra off
  have rev : ¬ M.Adj d.symm.fst d.symm.snd := fun h => off h.symm
  exact e.2 ((s.third sphere g m off e.1).trans
    (e.1.trans (s.third sphere g m rev e.1.symm).symm))

include sphere g in
theorem clears (t : Partner K F H d.fst d.snd) (m : Local.Full K M)
    (off : ¬ M.Adj d.fst d.snd) (a : Demand D p) (s : Flat D M p) :
    Hits D F p :=
  hits_iff.mpr fun b => off ((missed sphere g t a b).required sphere g m s)

include sphere g in
theorem together (d : K.Dart) (a : Demand D q)
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j) :
    ∃ F H, Partner K F H d.fst d.snd ∧ Hits D F q ∧
      ∀ M, Local.Full K M → ¬ M.Adj d.fst d.snd →
        ∀ p, Demand D p → Flat D M p → Hits D F p := by
  obtain ⟨F,H,t⟩ := all _ _ d.adj
  rcases either sphere g t a with h|h
  · exact ⟨F,H,t,h,fun _ m e _ b s => clears sphere g t m e b s⟩
  exact ⟨H,F,t.symm,h,fun _ m e _ b s => clears sphere g t.symm m e b s⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
