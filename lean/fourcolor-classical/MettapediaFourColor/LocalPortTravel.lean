import MettapediaFourColor.LocalPortExpose

/-!
# Moving the opening to a chosen rim edge

From an arbitrary legal four-port field a tour can visit any prescribed
edge of a pentagon, or at least one of any two prescribed edges of a
hexagon. The field at the destination is reconstructed from the same
route. It need not agree with an independently supplied pair there.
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

def Visit (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink) (n : G.Dart) :=
  ∃ h, Opened G n.fst n.snd h ∧ Tour D u (m,f) (n,h)

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart}

include sphere in
theorem Cycle.arrive (g : Geometry G) (c : Cycle D u d)
    (small : (rim D u).card ≤ 6) (start : Model D u p m f)
    (path : Vertex.Route (disk D u) p q) (i : Fin k)
    (free : ∃ a : Ink, ∀ t, t ≠ i → a ≠ word D d q t) :
    Visit D u m f (d i) := by
  obtain ⟨a,z⟩ := free
  have ok := Vertex.route_proper start.proper path
  have col : Vertex.Proper (exterior D (d i).fst (d i).snd) (centre u q a) := by
    apply centre_ok ok
    intro b hb e
    obtain ⟨w,rfl⟩ := c.onto b hb
    exact z w (fun v => e (congrArg d v))
  obtain ⟨o,b⟩ := project D sphere g (d i).adj col
  exact ⟨_,o,follow sphere g small start
    ⟨c.mem i,o,_,b,centre_off _ _ _⟩ path⟩

include sphere in
theorem Cycle.visit (g : Geometry G) (c : Cycle D u d)
    (at_m : left D m = u) (start : Opened G m.fst m.snd f)
    (small : (rim D u).card ≤ 6) {j : Fin k} (size : k = 5 ∧ j = 0 ∨ k = 6 ∧ j ≠ 0) :
    Visit D u m f (d 0) ∨ Visit D u m f (d j) := by
  obtain ⟨p,b⟩ := integrate D sphere g start
  have s : Model D u p m f := ⟨at_m,start,p,b,fun _ _ => rfl⟩
  obtain ⟨q,h,z⟩ := Cycle.expose sphere g c s.proper size
  have v := Cycle.arrive sphere g c small s h
  rcases z with ⟨a,l⟩|l|l
  · exact .inl (v 0 ⟨a,fun t _ => l t⟩)
  · exact .inl (v 0 ⟨_,fun t ne e => ne (l t e.symm)⟩)
  exact .inr (v j ⟨_,fun t ne e => ne (l t e.symm)⟩)

include sphere in
theorem pentagon (g : Geometry G) (at_m : left D m = u) (start : Opened G m.fst m.snd f)
    (size : (rim D u).card = 5) (at_n : left D n = u) :
    Visit D u m f n := by
  obtain ⟨d,c,rfl⟩ := index at_n size
  exact Or.elim (Cycle.visit sphere g c at_m start (by omega) (j := 0) (.inl ⟨rfl,rfl⟩)) id id

include sphere in
theorem hexagon (g : Geometry G) (at_m : left D m = u) (start : Opened G m.fst m.snd f)
    (size : (rim D u).card = 6) (at_n : left D n = u) {l : G.Dart}
    (at_l : left D l = u) (ne : l ≠ n) :
    Visit D u m f n ∨ Visit D u m f l := by
  obtain ⟨d,c,rfl⟩ := index at_n size
  obtain ⟨j,rfl⟩ := c.onto l ((on_rim _).mpr at_l)
  exact Cycle.visit sphere g c at_m start size.le (.inr ⟨rfl,fun e => ne (congrArg d e)⟩)

end
end FourColor.Augment.Local.Port.Dual
