import MettapediaFourColor.LocalPortSevenRigid
import MettapediaFourColor.LocalPortForced

/-!
# An exact two-chord criterion for a heptagon

The cut is at position zero. If the mark never moves then in the
exterior with only that edge deleted the ends stay equal and two
inequalities hold throughout its Kempe class. Conversely these
conditions suffice. Each half of the rim away from the mark then
uses all three other colours, so even the first slide is impossible.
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

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

abbrev Chords (D : Data G) (d : I → G.Dart) (p : Face D → Ink) :=
  let H := Vertex.forced (exterior D (d 0).fst (d 0).snd) p
  H.Adj (outer D (d 1)) (outer D (d 3)) ∧ H.Adj (outer D (d 4)) (outer D (d 6))

variable (g : Geometry G)
include sphere g in
theorem Few.conditions (c : Cycle D u d) (few : Few D u (d 0) f)
    (o : Opened G (d 0).fst (d 0).snd f) (b : Reads D (d 0).fst (d 0).snd p f) :
    Locked G (d 0).fst (d 0).snd f ∧ Chords D d p := by
  have reached (q) (path : Vertex.Route (exterior D (d 0).fst (d 0).snd) p q) :
      Offered D u (d 0) f d (word D d q) ∧ freeAt (word D d q) 0 := by
    obtain ⟨t,k⟩ := project D sphere g (d 0).adj (Vertex.route_proper (b.proper o) path)
    have s : Model D u q (d 0) _ := ⟨c.mem _,t,q,k,fun _ _ => rfl⟩
    exact ⟨⟨q,⟨_,_,s,along (to_edges sphere g o t b k path)⟩,rfl⟩,available sphere c s⟩
  refine ⟨?_,fun q path => ?_,fun q path => ?_⟩
  · intro l walk
    obtain ⟨q,k⟩ := integrate D sphere g (preserved o walk)
    have s : Model D u q (d 0) l := ⟨c.mem _,preserved o walk,q,k,fun _ _ => rfl⟩
    by_contra win
    obtain ⟨a,miss⟩ := (absent c).mp (Model.missing sphere g s win)
    obtain ⟨i,e⟩ := (Few.short sphere g c few).full
      (reached q (to_vertices sphere g o b k walk)).1 a
    exact miss i e.symm
  · exact (Few.triples sphere g c few (reached q path).1 (reached q path).2).1
  exact (Few.triples sphere g c few (reached q path).1 (reached q path).2).2.1

private theorem cover : ∀ a x y z : Ink, a ≠ x → a ≠ y → a ≠ z →
    x ≠ y → y ≠ z → x ≠ z → ∀ r : Ink, r ≠ a → r = x ∨ r = y ∨ r = z := by
  decide +kernel

theorem repeated (adj : Proper w) (sole : Sole w 0)
    (x : w 1 ≠ w 3) (y : w 4 ≠ w 6) :
    Seven.Full w ∧ ∀ i, freeAt w i → i = 0 := by
  have ne (i : I) (h : i ≠ 0) : w 0 ≠ w i := fun e => h (sole i e.symm)
  have first := cover _ _ _ _ (ne 1 (by decide)) (ne 2 (by decide)) (ne 3 (by decide))
    (adj 1) (adj 2) x
  have second := cover _ _ _ _ (ne 4 (by decide)) (ne 5 (by decide)) (ne 6 (by decide))
    (adj 4) (adj 5) y
  have all : Seven.Full w := by
    intro a
    by_cases h : a = w 0
    · exact ⟨0,h.symm⟩
    rcases first a h with j|j|j
    · exact ⟨1,j.symm⟩
    · exact ⟨2,j.symm⟩
    exact ⟨3,j.symm⟩
  refine ⟨all,fun i a => ?_⟩
  have s := (sole_iff all).mp a
  by_contra l
  have lo : i = 1 ∨ i = 2 ∨ i = 3 :=
    (first _ (ne i l).symm).imp (fun e => (s 1 e.symm).symm)
      (Or.imp (fun e => (s 2 e.symm).symm) (fun e => (s 3 e.symm).symm))
  have hi : i = 4 ∨ i = 5 ∨ i = 6 :=
    (second _ (ne i l).symm).imp (fun e => (s 4 e.symm).symm)
      (Or.imp (fun e => (s 5 e.symm).symm) (fun e => (s 6 e.symm).symm))
  exact (show ∀ i : I, (i = 1 ∨ i = 2 ∨ i = 3) → ¬(i = 4 ∨ i = 5 ∨ i = 6) by decide) i lo hi

include sphere g in
theorem Chords.forbid (c : Cycle D u d) (o : Opened G (d 0).fst (d 0).snd f)
    (b : Reads D (d 0).fst (d 0).snd p f)
    (lock : Locked G (d 0).fst (d 0).snd f) (links : Chords D d p)
    (w : Walk G (d 0).fst (d 0).snd f h)
    {k} (step : Slide D u (d 0) h n k) :
    n = d 0 ∧ ∃ t, (n,k) = (d 0,t) ∧ Walk G (d 0).fst (d 0).snd f t := by
  have a := preserved o w
  obtain ⟨q,v⟩ := integrate D sphere g a
  have path := to_vertices sphere g o b v w
  have s : Model D u q (d 0) h := ⟨c.mem _,a,q,v,fun _ _ => rfl⟩
  have adj : Proper (word D d q) := fun i => s.proper (pair sphere g c i)
  have eq : q u = q (outer D (d 0)) := by
    rw [← c.mem 0]
    exact (v.stalled a g).mpr (lock _ w)
  have sole : Sole (word D d q) 0 := by
    intro i e
    by_contra ne
    have diff : (d i).edge ≠ (d 0).edge := by
      intro z
      rcases (dart_edge_eq_iff _ _).mp z with t|t
      · exact ne (c.inj t)
      have t' := c.mem i
      rw [t] at t'
      exact outside sphere (c.mem 0) t'
    apply v.proper a (link D sphere diff)
    change q (left D (d i)) = q (outer D (d i))
    rw [c.mem i,eq]
    exact e.symm
  obtain ⟨all,only⟩ := repeated adj sole (links.1 _ path) (links.2 _ path)
  have t := Slide.keep sphere s step
  obtain ⟨i,rfl⟩ := c.onto n ((on_rim _).mpr t.site)
  have hi := only i (available sphere c t)
  subst i
  have single : Single G (d 0).fst (d 0).snd k := by
    by_contra win
    obtain ⟨a,h⟩ := (absent c).mp (Model.missing sphere g t win)
    obtain ⟨j,e⟩ := all a
    exact h j e.symm
  obtain ⟨r,k',off⟩ := t.read
  have same : q = r := by
    funext x
    by_cases e : x = u
    · subst x
      have l : r (left D (d 0)) = r (outer D (d 0)) := (k'.stalled t.opened g).mpr single
      rw [c.mem 0] at l
      exact eq.trans ((off _ (outside sphere (c.mem 0))).trans l.symm)
    exact off x e
  subst r
  exact ⟨rfl,k,rfl,to_edges sphere g o t.opened b k' path⟩

include sphere g in
theorem Chords.still (c : Cycle D u d) (o : Opened G (d 0).fst (d 0).snd f)
    (b : Reads D (d 0).fst (d 0).snd p f)
    (lock : Locked G (d 0).fst (d 0).snd f) (links : Chords D d p)
    {z : Station G} (t : Tour D u (d 0, f) z) :
      ∃ k, z = (d 0,k) ∧ Walk G (d 0).fst (d 0).snd f k := by
  induction t with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ step ih =>
    obtain ⟨k,rfl,path⟩ := ih
    cases step with
    | along e => exact ⟨_,rfl,path.tail e⟩
    | across s => exact (Chords.forbid sphere g c o b lock links path s).2

include sphere g in
theorem few_iff_chords (c : Cycle D u d) (o : Opened G (d 0).fst (d 0).snd f)
    (b : Reads D (d 0).fst (d 0).snd p f) :
    Few D u (d 0) f ↔ Locked G (d 0).fst (d 0).snd f ∧ Chords D d p := by
  refine ⟨fun z => Few.conditions sphere g c z o b,?_⟩
  rintro ⟨lock,links⟩
  have start : Model D u p (d 0) f := ⟨c.mem _,o,p,b,fun _ _ => rfl⟩
  apply (few_iff sphere g c start).mpr
  ext i
  rw [Finset.mem_singleton,Finset.mem_filter]
  constructor
  · rintro ⟨_,_,_,t⟩
    obtain ⟨_,e,_⟩ := Chords.still sphere g c o b lock links t
    exact (Prod.mk.inj e).1
  rintro rfl
  exact ⟨(on_rim _).mpr (c.mem 0),_,o,.refl⟩

end Cycle


end
end FourColor.Augment.Local.Port.Dual
