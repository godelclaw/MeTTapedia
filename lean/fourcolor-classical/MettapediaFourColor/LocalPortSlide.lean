import MettapediaFourColor.LocalPortDisk

/-!
# Changing the opening without touching the exterior

The move adds one common value to the completed differences along the
chosen facial walk. At the new gap, store zero and retain its actual
value as the sum of its ports. The resulting move is equivalent to
changing only the centre colour in a common disk colouring.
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

def Slide (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink)
    (n : G.Dart) (h : Sym2 V → Ink) :=
  left D n = u ∧ Opened G n.fst n.snd h ∧ ∃ a : Ink, ∀ d : G.Dart,
    complete G n.fst n.snd h d.edge = complete G m.fst m.snd f d.edge +
      if left D d = u ∨ left D d.symm = u then a else 0

include sphere in
theorem slide (s : Model D u p m f) (t : Model D u p n h) : Slide D u m f n h := by
  obtain ⟨w,b,v⟩ := s.read
  obtain ⟨k,c,l⟩ := t.read
  have off (j) (ne : j ≠ u) := (v j ne).symm.trans (l j ne)
  refine ⟨t.site,t.opened,w u + k u,fun d => ?_⟩
  have two : left D d ≠ left D d.symm :=
    BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere d
  rw [← b d,← c d]
  by_cases a : left D d = u
  · have e := two.symm.trans_eq a
    rw [ite_eq_left (.inl a),a,off _ e]
    exact (show ∀ x y z : Ink, x+y = z+y+(z+x) by decide +kernel) _ _ _
  rw [off _ a]
  by_cases e : left D d.symm = u
  · rw [ite_eq_left (.inr e),e]
    exact (show ∀ x y z : Ink, x+y = x+z+(z+y) by decide +kernel) _ _ _
  rw [ite_eq_right (not_or.mpr ⟨a,e⟩),add_zero,off _ e]

include sphere in
theorem Slide.keep (s : Model D u p m f) (z : Slide D u m f n h) : Model D u p n h := by
  obtain ⟨w,b,v⟩ := s.read
  obtain ⟨pos,o,a,eq⟩ := z
  let k := centre u w (w u + a)
  have off (j) (ne : j ≠ u) : w j = k j := centre_off _ _ _ _ ne
  have top : k u = w u + a := ite_eq_left rfl
  refine ⟨pos,o,k,fun d => ?_,fun j ne => (v j ne).trans (off j ne)⟩
  have two : left D d ≠ left D d.symm :=
    BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere d
  rw [eq d,← b d]
  by_cases a' : left D d = u
  · have e := two.symm.trans_eq a'
    rw [ite_eq_left (.inl a'),a',off _ e,top,add_right_comm]
  rw [off _ a']
  by_cases e : left D d.symm = u
  · rw [ite_eq_left (.inr e),e,top,add_assoc]
  rw [ite_eq_right (not_or.mpr ⟨a',e⟩),add_zero,off _ e]

include sphere in
theorem slide_iff (s : Model D u p m f) : Slide D u m f n h ↔ Model D u p n h :=
  ⟨Slide.keep sphere s,slide sphere s⟩

abbrev Station (G : SimpleGraph V) := G.Dart × (Sym2 V → Ink)

inductive Action (D : Data G) (u : Face D) : Station G → Station G → Prop where
  | along {m : G.Dart} {f h : Sym2 V → Ink} (e : Move G m.fst m.snd f h) : Action D u (m,f) (m,h)
  | across {m n : G.Dart} {f h : Sym2 V → Ink} (e : Slide D u m f n h) : Action D u (m,f) (n,h)

def Tour (D : Data G) (u : Face D) := Relation.ReflTransGen (Action D u)

theorem along (w : Walk G m.fst m.snd f h) : Tour D u (m,f) (m,h) := by
  induction w with
  | refl => exact .refl
  | tail _ z ih => exact ih.tail (.along z)

include sphere in
theorem follow (g : Geometry G) (small : (rim D u).card ≤ 6)
    (s : Model D u p m f) (t : Model D u q n h) (w : Vertex.Route (disk D u) p q) :
    Tour D u (m,f) (n,h) := by
  suffices z : ∀ b, Vertex.Route (disk D u) p b →
      ∃ i j, Model D u b i j ∧ Tour D u (m,f) (i,j) by
    obtain ⟨_,_,a,e⟩ := z _ w
    exact e.tail (.across (slide sphere a t))
  intro b r
  induction r with
  | refl => exact ⟨_,_,s,.refl⟩
  | tail _ e ih =>
    obtain ⟨i,j,a,z⟩ := ih
    obtain ⟨l,v,k,_,b,c,_,walk⟩ :=
      lift_step sphere g small ⟨m,(on_rim _).mpr s.site⟩ a.proper e
    exact ⟨l,k,c,(z.tail (.across (slide sphere a b))).trans (along walk.walk)⟩

end
end FourColor.Augment.Local.Port.Dual
