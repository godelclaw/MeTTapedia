import MettapediaFourColor.LocalPortInterval

/-!
# Moving through a punctured face

The larger move opens the entire face, performs a vertex Kempe
sequence on the punctured sphere and reinserts the centre with at
most one conflicting incidence. Both endpoints are four-port fields.
Different openings may be needed on the two sides of an exchange.
For faces of size at most six this gives exactly the earlier tours.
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

def Relay (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink)
    (n : G.Dart) (h : Sym2 V → Ink) :=
  ∃ p q, Model D u p m f ∧ Model D u q n h ∧ Vertex.Route (disk D u) p q

def Access (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink) (n : G.Dart) :=
  ∃ h, Relay D u m f n h

theorem Relay.last (r : Relay D u m f n h) : left D n = u ∧ Opened G n.fst n.snd h := by
  obtain ⟨_,_,_,t,_⟩ := r
  exact ⟨t.site,t.opened⟩

include sphere in
theorem Relay.trans (s : Relay D u m f n h) {l : G.Dart} {k : Sym2 V → Ink}
    (t : Relay D u n h l k) : Relay D u m f l k := by
  obtain ⟨p,q,a,b,w⟩ := s
  obtain ⟨r,v,c,e,y⟩ := t
  exact ⟨p,v,a,e,w.trans ((Model.common sphere b c (a := (0,1)) (by decide) rfl).trans y)⟩

include sphere in
theorem relay_iff (g : Geometry G) (s : Model D u p m f) (small : (rim D u).card ≤ 6) :
    Relay D u m f n h ↔ Tour D u (m,f) (n,h) := by
  constructor
  · rintro ⟨_,_,x,y,w⟩
    exact follow sphere g small x y w
  intro t
  obtain ⟨q,b,w⟩ := decode sphere g s t
  exact ⟨p,q,s,b,w⟩

include sphere in
theorem insert (g : Geometry G) (start : Model D u p m f)
    (path : Vertex.Route (disk D u) p q) (pos : left D n = u) (a : Ink)
    (free : ∀ i ∈ rim D u, i ≠ n → a ≠ q (outer D i)) :
    Access D u m f n := by
  have ok := centre_ok (m := n) (b := a) (Vertex.route_proper start.proper path) free
  obtain ⟨o,b⟩ := project D sphere g n.adj ok
  exact ⟨_,p,q,start,⟨pos,o,_,b,centre_off _ _ _⟩,path⟩

include sphere in
theorem returning (g : Geometry G) (s : Model D u p m f)
    (t : Vertex.Route (disk D u) p q) (small : (rim D u).card ≤ 7) :
    ∃ n h, Model D u q n h ∧ Relay D u m f n h := by
  let count (a : Ink) := (rim D u).filter fun d => q (outer D d) = a
  obtain ⟨a,one⟩ : ∃ a : Ink, (count a).card ≤ 1 := by
    by_contra! h
    have low : (∑ _a : Ink, (2:ℕ)) ≤ ∑ a : Ink, (count a).card :=
      Finset.sum_le_sum fun i _ => h i
    have cap : ∑ a : Ink, (count a).card = (rim D u).card := by
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
        |>.trans (by simp)
    rw [cap,Finset.sum_const,Finset.card_univ,show Fintype.card Ink = 4 by decide] at low
    change 8 ≤ _ at low
    omega
  obtain ⟨n,l,w⟩ : ∃ n ∈ rim D u, ∀ i ∈ count a, i = n := by
    by_cases ne : (count a).Nonempty
    · obtain ⟨n,r⟩ := ne
      exact ⟨n,(Finset.mem_filter.mp r).1,fun i v => Finset.card_le_one.mp one i v n r⟩
    exact ⟨m,(on_rim _).mpr s.site,fun i v => False.elim (ne ⟨i,v⟩)⟩
  have ok := centre_ok (m := n) (b := a) (Vertex.route_proper s.proper t)
    (fun i r v y => v (w i (Finset.mem_filter.mpr ⟨r,y.symm⟩)))
  obtain ⟨o,b⟩ := project D sphere g n.adj ok
  have endp : Model D u q n _ := ⟨(on_rim _).mp l,o,_,b,centre_off _ _ _⟩
  exact ⟨n,_,endp,p,q,s,endp,t⟩

end
end FourColor.Augment.Local.Port.Dual
