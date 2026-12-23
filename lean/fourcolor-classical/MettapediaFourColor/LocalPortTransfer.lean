import MettapediaFourColor.LocalPortEscape

/-!
# Transport along a common matching

The openings may be different edges of the same pentagon or hexagon.
For each surviving dual link off the centre it suffices to agree about
one named edge colour. The other edge colours can be completely
different, even on many disjoint cycles. This is automatic for two
pairs with a common first matching.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} {G F H K : SimpleGraph V} {x y : V} {f h : Sym2 V → Ink}

theorem walk_swap (w : Walk G x y f h) : Walk G y x f h := by
  induction w with
  | refl => exact .refl
  | @tail p q _ step ih =>
    obtain ⟨a,r,c⟩ := step
    have eq (i) : Interior y x i ↔ Interior x y i := and_comm
    have e : strand G y x p a = strand G x y p a := by
      ext i j
      simp only [strand,eq]
    refine ih.tail ⟨a,r,c.colour,(eq _).mpr c.start,?_,?_⟩
    · rw [Sym2.eq_swap,c.gap]
    intro i hi j ij
    rw [e,c.read i ((eq i).mp hi) j ij]

theorem locked_swap (z : Locked G x y f) : Locked G y x f :=
  fun _ w => (z _ (walk_swap w)).swap

namespace Dual
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink}

theorem Model.off_edge (s : Model D u p m f) (d : G.Dart)
    (l : left D d ≠ u) (r : left D d.symm ≠ u) (a : Ink) :
    p (left D d) + p (left D d.symm) = a ↔ (inkPair G f a).Adj d.fst d.snd := by
  have ne : d.edge ≠ m.edge := by
    intro e
    rcases (dart_edge_eq_iff d m).mp e with rfl|rfl
    · exact l s.site
    exact r s.site
  obtain ⟨_,t,h⟩ := s.read
  have nz : f d.edge ≠ 0 := mt (s.opened.zero _ _ d.adj).mp ne
  rw [h _ l,h _ r,t.edge ne]
  change f d.edge = a ↔ G.Adj d.fst d.snd ∧ (f d.edge = 0 ∨ f d.edge = a)
  rw [and_iff_right d.adj,or_iff_right nz]

include sphere in
theorem transfer (g : Geometry G) (small : (rim D u).card ≤ 6)
    (at_m : left D m = u) (at_n : left D n = u)
    (s : Opened G m.fst m.snd f) (t : Opened G n.fst n.snd h)
    {a : Ink} (nz : a ≠ 0)
    (common : ∀ d : G.Dart, left D d ≠ u → left D d.symm ≠ u →
      ((inkPair G f a).Adj d.fst d.snd ↔ (inkPair G h a).Adj d.fst d.snd)) :
    Tour D u (m,f) (n,h) := by
  obtain ⟨v,b⟩ := integrate D sphere g s
  obtain ⟨w,c⟩ := integrate D sphere g t
  have one : Model D u v m f := ⟨at_m,s,v,b,fun _ _ => rfl⟩
  have two : Model D u w n h := ⟨at_n,t,w,c,fun _ _ => rfl⟩
  apply follow sphere g small one two
  apply Vertex.from_support one.proper two.proper nz
  rintro _ _ ⟨l,r,_,d,rfl,rfl⟩
  rw [one.off_edge d l r,two.off_edge d l r]
  exact common d l r

include sphere in
theorem partners (g : Geometry G) (small : (rim D u).card ≤ 6)
    (at_m : left D m = u) (at_n : left D n = u)
    (s : Partner G F H m.fst m.snd) (t : Partner G F K n.fst n.snd) :
    Tour D u (m,duet F H) (n,duet F K) := by
  refine transfer sphere g small at_m at_n (entry (s.flow g).toSingle)
    (entry (t.flow g).toSingle) (a := (0,1)) (by decide) ?_
  intro d _ _
  rw [s.first_track,t.first_track]

theorem Escape.before (w : Tour D u (m, f) (n, h)) (t : Escape D u n h) : Escape D u m f := by
  obtain ⟨v,k,z,b⟩ := t
  exact ⟨v,k,w.trans z,b⟩

theorem escape_here (k : ¬Locked G m.fst m.snd f) : Escape D u m f := by
  unfold Locked at k
  push Not at k
  obtain ⟨h,z,b⟩ := k
  exact ⟨m,h,along z,b⟩

end Dual
end
end FourColor.Augment.Local.Port
