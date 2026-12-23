import MettapediaFourColor.LocalPortSix
import MettapediaFourColor.LocalPortRoutes

/-!
# Lifting a Kempe step on a punctured sphere

The punctured face is a vertex of the dual. Isolate that vertex,
retaining the names of all other faces. At size at most six every
individual Kempe step on this disk can be implemented with one choice
of opening and one fixed edge colour. The disk is allowed to have any
number of internal vertices and components.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def disk (u : Face D) : SimpleGraph (Face D) where
  Adj i j := i ≠ u ∧ j ≠ u ∧ i ≠ j ∧ ∃ d : G.Dart, left D d = i ∧ left D d.symm = j
  symm := by
    constructor
    rintro i j ⟨a,b,ne,d,rfl,rfl⟩
    exact ⟨b,a,ne.symm,d.symm,rfl,rfl⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

abbrev rim (u : Face D) := orbitFaceDarts D.toRotationSystem u

variable {D} {u : Face D} {m : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

def Off (u : Face D) (p q : Face D → Ink) := ∀ i, i ≠ u → p i = q i

/-- A single actual witness for the whole disk, including all its
interior differences. Only the centre colour is free. -/
structure Model (D : Data G) (u : Face D) (p : Face D → Ink)
    (m : G.Dart) (f : Sym2 V → Ink) : Prop where
  site : left D m = u
  opened : Opened G m.fst m.snd f
  read : ∃ t, Reads D m.fst m.snd t f ∧ Off u p t

theorem on_rim (d : G.Dart) : d ∈ rim D u ↔ left D d = u :=
  mem_orbitFaceDarts_iff _ _ _

theorem disk_le (e : left D m = u) : disk D u ≤ exterior D m.fst m.snd := by
  rintro i j ⟨a,b,ne,d,rfl,rfl⟩
  refine ⟨ne,d,?_,rfl,rfl⟩
  intro z
  rcases (dart_edge_eq_iff d m).mp z with rfl|rfl
  · exact a e
  exact b e

theorem Model.proper (b : Model D u p m f) : Vertex.Proper (disk D u) p := by
  obtain ⟨t,c,d⟩ := b.read
  intro i j ij
  rw [d _ ij.1,d _ ij.2.1]
  exact c.proper b.opened (disk_le b.site ij)

def centre (u : Face D) (p : Face D → Ink) (b : Ink) (v : Face D) :=
  if v = u then b else p v

theorem centre_off (u : Face D) (p : Face D → Ink) (b : Ink) : Off u p (centre u p b) :=
  fun _ e => (ite_eq_right e).symm

theorem outward {j : Face D} (ij : (exterior D m.fst m.snd).Adj u j) :
    ∃ d ∈ rim D u, d ≠ m ∧ left D d.symm = j := by
  obtain ⟨_,d,ne,e,h⟩ := ij
  exact ⟨d,(on_rim _).mpr e,fun t => ne (by rw [t]; rfl),h⟩

theorem centre_ok (c : Vertex.Proper (disk D u) p) {b : Ink}
    (free : ∀ i ∈ rim D u, i ≠ m → b ≠ p (left D i.symm)) :
    Vertex.Proper (exterior D m.fst m.snd) (centre u p b) := by
  have special (j) (e : (exterior D m.fst m.snd).Adj u j) :
      centre u p b u ≠ centre u p b j := by
    obtain ⟨d,g,n,rfl⟩ := outward e
    simpa only [centre,ite_true,ite_eq_right e.1.symm] using free d g n
  intro i j e
  by_cases a : i = u
  · subst i; exact special _ e
  by_cases b' : j = u
  · subst j; exact (special _ e.symm).symm
  rw [← centre_off _ _ _ i a,← centre_off _ _ _ j b']
  obtain ⟨ne,d,_,z,t⟩ := e
  exact c ⟨a,b',ne,d,z,t⟩

theorem centre_support {a b c : Ink}
    (common : Guard (rim D u)
      (fun d : G.Dart => p (left D d.symm)) (fun d : G.Dart => q (left D d.symm))
      a m b c)
    (same : ∀ ⦃i j⦄, (disk D u).Adj i j → (p i + p j = a ↔ q i + q j = a)) :
    ∀ ⦃i j⦄, (exterior D m.fst m.snd).Adj i j →
      (centre u p b i + centre u p b j = a ↔ centre u q c i + centre u q c j = a) := by
  have special (j) (e : (exterior D m.fst m.snd).Adj u j) :
      centre u p b u + centre u p b j = a ↔ centre u q c u + centre u q c j = a := by
    obtain ⟨d,g,n,rfl⟩ := outward e
    simpa only [centre,ite_true,ite_eq_right e.1.symm] using (common d g n).2.2
  intro i j e
  by_cases a' : i = u
  · subst i; exact special _ e
  by_cases b' : j = u
  · subst j; rw [add_comm,add_comm (centre u q c i)]; exact special _ e.symm
  obtain ⟨ne,d,_,z,t⟩ := e
  simpa only [centre,ite_eq_right a',ite_eq_right b'] using same (i := i) (j := j) ⟨a',b',ne,d,z,t⟩

include sphere in
theorem lift_step (g : Geometry G) (small : (rim D u).card ≤ 6) (ne : (rim D u).Nonempty)
    (c : Vertex.Proper (disk D u) p) (e : Vertex.Step (disk D u) p q) :
    ∃ m f h a, Model D u p m f ∧ Model D u q m h ∧ a ≠ 0 ∧ FixedWalk G m.fst m.snd a f h := by
  have v := Vertex.route_proper c (.single e)
  obtain ⟨a,nz,r,rfl⟩ := e
  let q := Vertex.flip (disk D u) p a r
  have changes (d : G.Dart) :
      let i := left D d.symm
      q i = p i ∨ (Active a (p r) (p i) ∧ q i = p i + a) := by
    intro i
    unfold q Vertex.flip
    split
    next t => exact .inr ⟨Vertex.two_colours t,rfl⟩
    exact .inl rfl
  obtain ⟨m,mem,b,k,ok⟩ := shelter (p := fun d : G.Dart => p (left D d.symm))
    (q := fun d : G.Dart => q (left D d.symm)) (r := p r) small ne nz changes
  have pos := (on_rim _).mp mem
  have t := centre_ok (m := m) (b := b) c (fun d z n => (ok d z n).1)
  have w := centre_ok (m := m) (b := k) v (fun d z n => (ok d z n).2.1)
  obtain ⟨o,l⟩ := project D sphere g m.adj t
  obtain ⟨h,z⟩ := project D sphere g m.adj w
  refine ⟨m,_,_,a,⟨pos,o,_,l,centre_off _ _ _⟩,⟨pos,h,_,z,centre_off _ _ _⟩,
    nz,all_choices g o h nz ?_⟩
  exact (support_iff sphere o h l z).mpr (centre_support ok (fun _ _ d => (Vertex.flip_at c d).2))

end
end FourColor.Augment.Local.Port.Dual
