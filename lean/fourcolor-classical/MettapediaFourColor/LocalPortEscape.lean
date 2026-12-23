import MettapediaFourColor.LocalPortSlide

/-!
# Exact disk reachability with moving openings

A tour consists only of single component exchanges and additions to
the rim. On a face of size at most six such a tour can finish exactly
when the initial disk colouring can reach one omitting a boundary
colour. Every intermediate disk state retains one common witness.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

include sphere in
theorem Model.common (s : Model D u p m f) (t : Model D u q m h)
    {a : Ink} (nz : a ≠ 0) (same : inkPair G f a = inkPair G h a) :
    Vertex.Route (disk D u) p q := by
  obtain ⟨_,b,d⟩ := s.read
  obtain ⟨_,c,e⟩ := t.read
  apply Vertex.from_support s.proper t.proper nz
  intro i j ij
  rw [d _ ij.1,d _ ij.2.1,e _ ij.1,e _ ij.2.1]
  exact (support_iff sphere s.opened t.opened b c).mp same (disk_le s.site ij)

include sphere in
theorem decode (g : Geometry G) (s : Model D u p m f) {z : Station G}
    (w : Tour D u (m, f) z) :
    ∃ q, Model D u q z.1 z.2 ∧ Vertex.Route (disk D u) p q := by
  induction w with
  | refl => exact ⟨p,s,.refl⟩
  | tail _ step ih =>
    obtain ⟨v,t,k⟩ := ih
    cases step with
    | across e => exact ⟨v,Slide.keep sphere t e,k⟩
    | @along i j l e =>
      obtain ⟨a,r,c⟩ := e
      have o := c.opened t.opened
      obtain ⟨b,v⟩ := integrate D sphere g o
      have endp : Model D u b i l := ⟨t.site,o,b,v,fun _ _ => rfl⟩
      exact ⟨b,endp,k.trans (Model.common sphere t endp c.colour (c.fixed t.opened).symm)⟩

include sphere in
theorem tour_iff (g : Geometry G) (small : (rim D u).card ≤ 6)
    (s : Model D u p m f) (t : Model D u q n h) :
    Tour D u (m,f) (n,h) ↔ Vertex.Route (disk D u) p q := by
  refine ⟨fun z => ?_,follow sphere g small s t⟩
  obtain ⟨_,v,w⟩ := decode sphere g s z
  exact w.trans (Model.common sphere v t (a := (0,1)) (by decide) rfl)

def Missing (D : Data G) (u : Face D) (p : Face D → Ink) :=
  ∃ a : Ink, ∀ d ∈ rim D u, a ≠ p (left D d.symm)

def Escape (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink) :=
  ∃ n : G.Dart, ∃ h, Tour D u (m,f) (n,h) ∧ ¬ Single G n.fst n.snd h

include sphere in
theorem Model.missing (g : Geometry G) (s : Model D u p m f) (win : ¬Single G m.fst m.snd f) :
    Missing D u p := by
  obtain ⟨t,b,e⟩ := s.read
  refine ⟨t u,fun d mem => ?_⟩
  have pos := (on_rim _).mp mem
  have ne : left D d.symm ≠ u :=
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere d).symm.trans_eq pos
  rw [e _ ne,← pos]
  have z : amount G f m.fst ≠ 0 := mt (s.opened.stalled g).mp win
  have h := (s.opened.fill g z).2.1 _ _ d.adj
  exact fun eq => h ((b d).symm.trans ((ink_zero _ _).mpr eq))

include sphere in
theorem Missing.finish (g : Geometry G) (pos : left D m = u)
    (c : Vertex.Proper (disk D u) p) (e : Missing D u p) :
    ∃ f, Model D u p m f ∧ ¬Single G m.fst m.snd f := by
  obtain ⟨a,v⟩ := e
  have ok := centre_ok (m := m) (b := a) c (fun d w _ => v d w)
  obtain ⟨o,b⟩ := project D sphere g m.adj ok
  refine ⟨_,⟨pos,o,_,b,centre_off _ _ _⟩,fun s => ?_⟩
  have t := (b.stalled o g).mpr s
  change centre u p a (left D m) = centre u p a (left D m.symm) at t
  have ne : left D m.symm ≠ u :=
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere m).symm.trans_eq pos
  rw [pos,centre,centre,ite_eq_left rfl,ite_eq_right ne] at t
  exact v m ((on_rim _).mpr pos) t

include sphere in
theorem escape_iff (g : Geometry G) (small : (rim D u).card ≤ 6)
    (s : Model D u p m f) :
    Escape D u m f ↔ ∃ q, Vertex.Route (disk D u) p q ∧ Missing D u q := by
  constructor
  · rintro ⟨n,h,w,z⟩
    obtain ⟨q,t,r⟩ := decode sphere g s w
    exact ⟨q,r,Model.missing sphere g t z⟩
  rintro ⟨q,w,h⟩
  obtain ⟨v,t,b⟩ := Missing.finish sphere g s.site (Vertex.route_proper s.proper w) h
  exact ⟨m,v,follow sphere g small s t w,b⟩

include sphere in
theorem Escape.colour (g : Geometry G) (s : Model D u p m f) (e : Escape D u m f) :
    TaitColorable G := by
  obtain ⟨n,h,w,b⟩ := e
  obtain ⟨_,t,_⟩ := decode sphere g s w
  exact t.opened.colour g (mt (t.opened.stalled g).mp b)

end
end FourColor.Augment.Local.Port.Dual
