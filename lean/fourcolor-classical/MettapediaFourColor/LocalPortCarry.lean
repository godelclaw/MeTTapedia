import MettapediaFourColor.LocalPortDoubleGap

/-!
# An exact test with prescribed witnesses

The vertex exchange happens on the common exterior. The old diagonal
then has the prescribed nonzero difference. Reinsert it, leaving the
new one out, and project to four ports there. All remaining choices
with the same fixed colour support are whole edge exchanges there.
-/
namespace FourColor.Augment.Local.Port.Dual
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

variable {a : Ink}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem contains_gap (t : Opened G n.fst n.snd h) :
    (inkPair G h a).Adj n.fst n.snd :=
  ⟨n.adj,.inl ((t.zero _ _ n.adj).mpr rfl)⟩

include sphere in
theorem cross_fixed (g : Geometry G) (ne : m.edge ≠ n.edge)
    (s : Single G m.fst m.snd f) (b : Reads D m.fst m.snd p f)
    (use : (inkPair G f a).Adj n.fst n.snd) (k : Breaks D m n p a)
    (t : Opened G n.fst n.snd h) (c : Reads D n.fst n.snd (cross D m n p a) h) :
    inkPair G f a = inkPair G h a := by
  have proper : Vertex.Proper (window D m n) p :=
    fun _ _ z => b.proper (entry s) (window_le D m n z)
  have old : (inkPair G h a).Adj m.fst m.snd :=
    (read_fixed c t ne).mpr (cross_mark g s b k)
  ext i j
  by_cases ij : G.Adj i j
  · let d : G.Dart := ⟨(i,j),ij⟩
    by_cases u : d.edge = m.edge
    · change d.edge ∈ (inkPair G f a).edgeSet ↔ d.edge ∈ (inkPair G h a).edgeSet
      rw [u]
      exact iff_of_true (contains_gap (entry s)) old
    by_cases v : d.edge = n.edge
    · change d.edge ∈ (inkPair G f a).edgeSet ↔ d.edge ∈ (inkPair G h a).edgeSet
      rw [v]
      exact iff_of_true use (contains_gap t)
    change (inkPair G f a).Adj d.fst d.snd ↔ (inkPair G h a).Adj d.fst d.snd
    rw [read_fixed b (entry s) u,read_fixed c t v]
    exact (Vertex.flip_at proper ⟨(link D sphere u).ne,d,u,v,rfl,rfl⟩).2
  simp [inkPair,ij]

include sphere in
theorem break_iff (g : Geometry G) (ne : m.edge ≠ n.edge)
    (s : Single G m.fst m.snd f) (b : Reads D m.fst m.snd p f) (nz : a ≠ 0) :
    (inkPair G f a).Adj n.fst n.snd ∧ Breaks D m n p a ↔
      ∃ h, Opened G n.fst n.snd h ∧ inkPair G f a = inkPair G h a := by
  constructor
  · rintro ⟨use,k⟩
    obtain ⟨t,c⟩ := project D sphere g n.adj (cross_proper g s b nz k)
    exact ⟨_,t,cross_fixed sphere g ne s b use k t c⟩
  rintro ⟨h,t,same⟩
  exact ⟨by rw [same]; exact contains_gap t,necessary_break sphere g ne s b t same⟩

include sphere in
theorem carry (g : Geometry G) (ne : m.edge ≠ n.edge)
    (s : Single G m.fst m.snd f) (b : Reads D m.fst m.snd p f)
    (nz : a ≠ 0) (t : Opened G n.fst n.snd h) (same : inkPair G f a = inkPair G h a) :
    Breaks D m n p a ∧
    ∃ r, Opened G n.fst n.snd r ∧ Reads D n.fst n.snd (cross D m n p a) r ∧
      inkPair G f a = inkPair G r a ∧ FixedWalk G n.fst n.snd a r h := by
  have k := necessary_break sphere g ne s b t same
  obtain ⟨e,c⟩ := project D sphere g n.adj (cross_proper g s b nz k)
  have z := cross_fixed sphere g ne s b (by rw [same]; exact contains_gap t) k e c
  exact ⟨k,_,e,c,z,all_choices g e t nz (z.symm.trans same)⟩

end
end FourColor.Augment.Local.Port.Dual
