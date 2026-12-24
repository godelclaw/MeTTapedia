import MettapediaFourColor.LocalPortRegionGame

/-!
# Choosing between the two partners at an edge

Two partners cannot both miss a demand. Moreover a missed demand
must agree across the chosen edge and distinguish its two opposite
corners. Thus an edge with at most one exceptional test suffices to
meet the whole family in a single matching.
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
theorem shared_zero (t : Partner K F H x y) (a : Flat D F p) (b : Flat D H p)
    (i : V) : loadAt D F p i = 0 := by
  have off (u : V) (ux : u ≠ x) (uy : u ≠ y) : loadAt D F p u = 0 := by
    obtain ⟨v,e⟩ := t.second.hit u
    have ne : ¬ F.Adj u v := by
      intro c
      exact (Sym2.eq_iff.mp ((t.shared u v).mp ⟨c,e⟩)).elim
        (fun z => ux z.1) (fun z => uy z.1)
    have h := t.second.sub e
    rw [jump sphere g t.first a ⟨h,ne⟩,b.same h e,ink_twice]
  by_cases ix : i = x
  · subst i
    obtain ⟨v,_,e,_,ne,_⟩ := arms g t.edge
    have r : ¬ F.Adj x v := fun h => ne (t.first.unique t.mark.1 h)
    exact (carry sphere g t.first a ⟨e,r⟩).trans (off v e.ne.symm ne.symm)
  by_cases iy : i = y
  · subst i
    obtain ⟨v,_,e,_,ne,_⟩ := arms g t.edge.symm
    have r : ¬ F.Adj y v := fun h => ne (t.first.unique t.mark.1.symm h)
    exact (carry sphere g t.first a ⟨e,r⟩).trans (off v ne.symm e.ne.symm)
  exact off i ix iy

include sphere g in
theorem either (t : Partner K F H x y) (a : Demand D p) :
    Hits D F p ∨ Hits D H p := by
  rw [hits_iff,hits_iff]
  by_contra! h
  apply a
  rw [← total h.1]
  exact Finset.sum_eq_zero fun i _ => shared_zero sphere g t h.1 h.2 i

def Exceptional (D : Data K) (d : K.Dart) (p : Face D → Ink) :=
  p (left D d) = p (outer D d) ∧
  p (corner D d.fst d.snd d.adj) ≠ p (corner D d.snd d.fst d.adj.symm)

include sphere g in
theorem missed (t : Partner K F H d.fst d.snd) (a : Demand D p) (s : Flat D F p) :
    Exceptional D d p := by
  refine ⟨s d t.mark.1,fun e => a ?_⟩
  rw [poles sphere g t s,ink_zero]
  exact e

def Covers (D : Data K) (M : SimpleGraph V) (T : Set (Face D → Ink)) :=
  ∀ p ∈ T, Hits D M p

variable {T : Set (Face D → Ink)}

include sphere g in
theorem select (t : Partner K F H d.fst d.snd)
    (tests : ∀ p ∈ T, Demand D p)
    (unique : ∀ p ∈ T, ∀ q ∈ T, Exceptional D d p → Exceptional D d q → p = q) :
    Covers D F T ∨ Covers D H T := by
  by_contra! h
  have gap (M : SimpleGraph V) (u : ¬ Covers D M T) : ∃ p ∈ T, Flat D M p := by
    unfold Covers at u
    simp only [hits_iff] at u
    push Not at u
    exact u
  obtain ⟨p,hp,a⟩ := gap F h.1
  obtain ⟨q,hq,b⟩ := gap H h.2
  have eq := unique p hp q hq (missed sphere g t (tests p hp) a)
    (missed sphere g t.symm (tests q hq) b)
  subst q
  exact (either sphere g t (tests p hp)).elim (fun k => hits_iff.mp k a)
    (fun k => hits_iff.mp k b)

include sphere g in
theorem pair (a : Demand D p) (b : Demand D q)
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j) :
    ∃ M, Local.Full K M ∧ Hits D M p ∧ Hits D M q := by
  obtain ⟨d,r⟩ := a.edge
  obtain ⟨F,H,t⟩ := all _ _ d.adj
  rcases either sphere g t b with u|u
  · exact ⟨F,t.first,⟨d,t.mark.1,r⟩,u⟩
  exact ⟨H,t.second,⟨d,t.mark.2,r⟩,u⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
