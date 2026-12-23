import MettapediaFourColor.LocalPortRelay
import MettapediaFourColor.LocalPortSeven

/-!
# Four accessible openings on an actual heptagon

The seven positions are ordered by the face permutation, starting at
the current opening. The two interval choices are implemented on the
same exterior. At any intermediate state the centre can be put back
with at most one conflict.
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

open Seven

variable {d : I → G.Dart} {i j : I}

include sphere in
theorem Cycle.force (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    {P : W → Prop} (choice : Seven.force P (word D d p)) :
    ∃ q, Vertex.Route (disk D u) p q ∧ P (word D d q) := by
  obtain ⟨a,nz,i,t,b⟩ := choice
  obtain ⟨l,e,h,q,r,y⟩ := Cycle.interval sphere g c ok nz t
  exact ⟨q,r,y.symm ▸ b l e h⟩

include sphere in
theorem Cycle.free (g : Geometry G) (c : Cycle D u d)
    (ok : Vertex.Proper (disk D u) p) (choice : Seven.twice i j (word D d p)) :
    ∃ q, Vertex.Route (disk D u) p q ∧ Seven.free i j (word D d q) := by
  have one {r : Face D → Ink} (h : Vertex.Route (disk D u) p r)
      (w : Seven.once i j (word D d r)) :
      ∃ q, Vertex.Route (disk D u) p q ∧ Seven.free i j (word D d q) := by
    rcases w with t|t
    · exact ⟨r,h,t⟩
    obtain ⟨q,v,a⟩ := Cycle.force sphere g c (Vertex.route_proper ok h) t
    exact ⟨q,h.trans v,a⟩
  rcases choice with w|w
  · exact one .refl w
  obtain ⟨r,h,z⟩ := Cycle.force sphere g c ok w
  exact one h z

include sphere in
theorem Cycle.name (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    (unique : ∀ l, l ≠ 0 → word D d p l ≠ word D d p 0) :
    ∃ q, Vertex.Route (disk D u) p q ∧ Seven.success (word D d q) := by
  let e := Equiv.swap (word D d p 0) (0 : Ink)
  let r := e ∘ p
  have first : Vertex.Route (disk D u) p r := swap_route ok _ _
  have pr := Vertex.route_proper ok first
  have zero : word D d r 0 = 0 := Equiv.swap_apply_left _ _
  have ne : word D d r 1 ≠ 0 := (e.injective.ne (unique 1 (by decide))).trans_eq zero
  let a := Equiv.swap (word D d r 1) A
  let t := a ∘ r
  have second : Vertex.Route (disk D u) r t := swap_route pr _ _
  have pt := Vertex.route_proper pr second
  have z : word D d t 0 = 0 := by
    change a (word D d r 0) = 0
    rw [zero]
    exact Equiv.swap_apply_of_ne_of_ne ne.symm (by decide)
  have one : word D d t 1 = A := Equiv.swap_apply_left _ _
  have far (l) (h : l ≠ 0) : word D d t l ≠ word D d t 0 :=
    a.injective.ne (e.injective.ne (unique l h))
  have two : word D d t 2 ≠ A := (pt (Cycle.pair sphere g c 1)).symm.trans_eq one
  let b := Equiv.swap (word D d t 2) B
  let v := b ∘ t
  have third : Vertex.Route (disk D u) t v := swap_route pt _ _
  have pv := Vertex.route_proper pt third
  have z' : word D d v 0 = 0 := by
    change b (word D d t 0) = 0
    rw [z]
    exact Equiv.swap_apply_of_ne_of_ne ((far 2 (by decide)).trans_eq z).symm (by decide)
  have one' : word D d v 1 = A := by
    change b (word D d t 1) = A
    rw [one]
    exact Equiv.swap_apply_of_ne_of_ne two.symm (by decide)
  exact ⟨v,(first.trans second).trans third,
    Seven.reach (fun l => pv (Cycle.pair sphere g c l)) z' one' (Equiv.swap_apply_left _ _)
      (fun l h => (b.injective.ne (far l h)).trans_eq z')⟩


include sphere in
theorem Cycle.beyond (g : Geometry G) (c : Cycle D u d)
    (start : Model D u p (d 0) f) (nonzero : i ≠ 0) (order : i < j) :
    ∃ l, l ≠ 0 ∧ l ≠ i ∧ l ≠ j ∧ Access D u (d 0) f (d l) := by
  obtain ⟨e,ne,ei,ej⟩ :=
    (show ∀ i j : I, ∃ l : I, l ≠ 0 ∧ l ≠ i ∧ l ≠ j by decide +kernel) i j
  by_cases win : ¬Single G (d 0).fst (d 0).snd f
  · obtain ⟨a,t⟩ := Model.missing sphere g start win
    exact ⟨e,ne,ei,ej,insert sphere g start .refl (c.mem e) a (fun x v _ => t x v)⟩
  have unique (l : I) (ne : l ≠ 0) : word D d p l ≠ word D d p 0 := by
    obtain ⟨r,y,h⟩ := start.read
    have same : r (left D (d 0)) = r (outer D (d 0)) :=
      (y.stalled start.opened g).mpr (not_not.mp win)
    have diff : (d l).edge ≠ (d 0).edge := by
      intro eq
      rcases (dart_edge_eq_iff _ _).mp eq with z|z
      · exact ne (c.inj z)
      have t := c.mem l
      rw [z] at t
      exact outside sphere (c.mem 0) t
    have z := y.proper start.opened (link D sphere diff)
    change r (left D (d l)) ≠ r (outer D (d l)) at z
    unfold word
    rw [h _ (outside sphere (c.mem l)),h _ (outside sphere (c.mem 0)),← same, c.mem 0]
    rw [c.mem l] at z
    exact z.symm
  obtain ⟨q,h,b⟩ := Cycle.name sphere g c start.proper unique
  obtain ⟨r,v,a,h0,hi,hj,only⟩ :=
    Cycle.free sphere g c (Vertex.route_proper start.proper h) (b i j nonzero order)
  have pick : ∃ l : I, l ≠ 0 ∧ l ≠ i ∧ l ≠ j ∧ ∀ x, word D d r x = a → x = l := by
    by_cases occ : ∃ l, word D d r l = a
    · obtain ⟨l,z⟩ := occ
      exact ⟨l,fun k => h0 (z.symm.trans (congrArg _ k)),
        fun k => hi (z.symm.trans (congrArg _ k)),fun k => hj (z.symm.trans (congrArg _ k)),
        fun x t => only x t l z⟩
    exact ⟨e,ne,ei,ej,fun x t => False.elim (occ ⟨x,t⟩)⟩
  obtain ⟨l,n0,ni,nj,mark⟩ := pick
  refine ⟨l,n0,ni,nj,insert sphere g start (h.trans v) (c.mem l) a ?_⟩
  intro x mem n t
  obtain ⟨z,rfl⟩ := c.onto _ mem
  exact n (congrArg d (mark z t.symm))

include sphere in
theorem heptagon (g : Geometry G) (at_m : left D m = u)
    (start : Opened G m.fst m.snd f) (size : (rim D u).card = 7) :
    4 ≤ ((rim D u).filter (Access D u m f)).card := by
  obtain ⟨d,c,rfl⟩ := index at_m size
  obtain ⟨p,h⟩ := integrate D sphere g start
  have first : Model D u p (d 0) f := ⟨at_m,start,p,h,fun _ _ => rfl⟩
  have jump (i j : I) (a : i ≠ 0) (b : j ≠ 0) (v : i ≠ j) :
      ∃ l, l ≠ 0 ∧ l ≠ i ∧ l ≠ j ∧ Access D u (d 0) f (d l) := by
    rcases lt_or_gt_of_ne v with r|r
    · exact Cycle.beyond sphere g c first a r
    obtain ⟨l,x,y,z,t⟩ := Cycle.beyond sphere g c first b r
    exact ⟨l,x,z,y,t⟩
  obtain ⟨i,a,b,_,e⟩ := jump 1 2 (by decide) (by decide) (by decide)
  obtain ⟨j,y,z,_,r⟩ := jump i 1 a (by decide) b
  obtain ⟨l,k,o,v,w⟩ := jump j i y a z
  have sub : ({d 0,d i,d j,d l} : Finset G.Dart) ⊆
      (rim D u).filter (Access D u (d 0) f) := by
    have ok (x) (t : Access D u (d 0) f (d x)) :
        d x ∈ (rim D u).filter (Access D u (d 0) f) :=
      Finset.mem_filter.mpr ⟨(on_rim _).mpr (c.mem x),t⟩
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨ok 0 ⟨f,p,p,first,first,.refl⟩,ok i e,ok j r,ok l w⟩
  have four : ({d 0,d i,d j,d l} : Finset G.Dart).card = 4 := by
    simp [c.inj.eq_iff,a.symm,y.symm,k.symm,z.symm,o.symm,v.symm]
  exact four ▸ Finset.card_le_card sub


end
end FourColor.Augment.Local.Port.Dual
