import MettapediaFourColor.LocalPortMatching
import MettapediaFourColor.LocalPortPath

/-!
# Transport through two openings

Keep every dual edge except the two marked primal edges. Requiring a
single dart to avoid both marks makes the construction work even when
different primal edges have the same two faces. A field at one gap
can be carried to the other, preserving the chosen colour class plus
the gap, exactly when deleting the second mark breaks the connection
across the first. One whole vertex component suffices to move the gap.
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

def window (D : Data G) (m n : G.Dart) : SimpleGraph (Face D) where
  Adj i j := i ≠ j ∧ ∃ d : G.Dart, d.edge ≠ m.edge ∧ d.edge ≠ n.edge ∧
    left D d = i ∧ left D d.symm = j
  symm := by
    constructor
    rintro i j ⟨ne,d,u,v,rfl,rfl⟩
    exact ⟨ne.symm,d.symm,by simpa using u,by simpa using v,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem window_le (D : Data G) (m n : G.Dart) :
    window D m n ≤ exterior D m.fst m.snd := by
  rintro i j ⟨h,d,u,_,rfl,rfl⟩
  exact ⟨h,d,u,rfl,rfl⟩

def Breaks (D : Data G) (m n : G.Dart) (p : Face D → Ink) (a : Ink) :=
  ¬(Vertex.chains (window D m n) p a).Reachable (left D m) (left D m.symm)

theorem read_fixed (b : Reads D m.fst m.snd p f) (s : Opened G m.fst m.snd f)
    {d : G.Dart} (u : d.edge ≠ m.edge) :
    (inkPair G f a).Adj d.fst d.snd ↔ p (left D d) + p (left D d.symm) = a := by
  have nz : f d.edge ≠ 0 := mt (s.zero _ _ d.adj).mp u
  rw [b.edge u]
  exact ⟨fun e => e.2.resolve_left nz,fun k => ⟨d.adj,.inr k⟩⟩

theorem common_fixed (b : Reads D m.fst m.snd p f) (s : Opened G m.fst m.snd f)
    (c : Reads D n.fst n.snd q h) (t : Opened G n.fst n.snd h)
    (same : inkPair G f a = inkPair G h a) :
    ∀ ⦃i j⦄, (window D m n).Adj i j → (p i + p j = a ↔ q i + q j = a) := by
  rintro _ _ ⟨_,d,u,v,rfl,rfl⟩
  rw [← read_fixed b s u,← read_fixed c t v,same]

include sphere in
theorem necessary_break (g : Geometry G) (ne : m.edge ≠ n.edge)
    (s : Single G m.fst m.snd f) (b : Reads D m.fst m.snd p f)
    (t : Opened G n.fst n.snd h) (same : inkPair G f a = inkPair G h a) :
    Breaks D m n p a := by
  obtain ⟨q,c⟩ := integrate D sphere g t
  intro path
  have e := constant_on_chain (common_fixed b (entry s) c t same) path
  have z : p (left D m) = p (left D m.symm) := (b.stalled (entry s) g).mpr s
  rw [z] at e
  exact c.proper t (link D sphere ne) (add_left_cancel e)

def cross (D : Data G) (m n : G.Dart) (p : Face D → Ink) (a : Ink) :=
  Vertex.flip (window D m n) p a (left D m)

theorem cross_mark (g : Geometry G) (s : Single G m.fst m.snd f)
    (b : Reads D m.fst m.snd p f) (k : Breaks D m n p a) :
    cross D m n p a (left D m) + cross D m n p a (left D m.symm) = a := by
  have z : p (left D m) = p (left D m.symm) := (b.stalled (entry s) g).mpr s
  unfold cross Vertex.flip
  rw [ite_eq_left (.refl _),ite_eq_right k,z,add_comm _ a,add_assoc,ink_twice,add_zero]

theorem cross_proper (g : Geometry G) (s : Single G m.fst m.snd f)
    (b : Reads D m.fst m.snd p f) (nz : a ≠ 0) (k : Breaks D m n p a) :
    Vertex.Proper (exterior D n.fst n.snd) (cross D m n p a) := by
  have e : cross D m n p a (left D m) ≠ cross D m n p a (left D m.symm) :=
    mt (ink_zero _ _).mpr ((cross_mark g s b k).trans_ne nz)
  rintro _ _ ⟨l,d,v,rfl,rfl⟩
  by_cases u : d.edge = m.edge
  · rcases (dart_edge_eq_iff d m).mp u with rfl|rfl
    · exact e
    exact e.symm
  have proper : Vertex.Proper (window D m n) p :=
    fun _ _ z => b.proper (entry s) (window_le D m n z)
  exact Vertex.flip_proper proper ⟨l,d,u,v,rfl,rfl⟩

end
end FourColor.Augment.Local.Port.Dual
