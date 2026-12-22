import MettapediaFourColor.LocalBeltSupply

/-!
# A bypass forces a chain between two large faces

In the dual follow possible marks, retaining the same perfect matching
throughout. If the original endpoints communicate with all marks removed,
deleting just the original dual link separates its two sides in this
dual graph. On either side there must be a face where the marks fail
the local bit test. Otherwise the indicator of that side cancels face
by face but jumps once. Thus a failed exchange requires two distinct
large faces, joined by possible marks through the original edge.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H S : SimpleGraph V}
  [DecidableRel G.Adj] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

namespace FaceCut

abbrev face (u : G.Dart) := dartOrbitFace D.toRotationSystem u

/-- Dual reachability using only S, with one undirected edge omitted. -/
inductive Across (S : SimpleGraph V) (e : Sym2 V) (f : OrbitFace D.toRotationSystem) :
    OrbitFace D.toRotationSystem → Prop
  | start : Across S e f f
  | step (u : G.Dart) : S.Adj u.fst u.snd → u.edge ≠ e →
      Across S e f (face D u) → Across S e f (face D u.symm)

def left (S : SimpleGraph V) (d : G.Dart) := Across D S d.edge (face D d)

theorem constant {d : G.Dart} (p : OrbitFace D.toRotationSystem → Ink)
    (same : ∀ u : G.Dart, S.Adj u.fst u.snd → u.edge ≠ d.edge →
      p (face D u) = p (face D u.symm))
    {f} (h : left D S d f) : p (face D d) = p f := by
  induction h with
  | start => rfl
  | step u a n _ ih => exact ih.trans (same u a n)

include sphere in
theorem disjoint (g : Geometry G) (d : G.Dart) (m : S.Adj d.fst d.snd)
    (path : (G \ S).Reachable d.fst d.snd) :
    ∀ f, left D S d f → ¬left D S d.symm f := by
  obtain ⟨p,hp⟩ := jump_field D S sphere g d.adj path
  intro f a b
  have u := constant D p (fun z t => (hp z t).mpr) a
  have v := constant D p (d := d.symm) (S := S) (fun z t n => (hp z t).mpr
    (fun eq => n (eq.trans (by exact Sym2.eq_swap)))) b
  exact (hp d m).mp (u.trans v.symm) rfl

theorem end_face (d : G.Dart) (m : S.Adj d.fst d.snd)
    (split : ∀ f, left D S d f → ¬left D S d.symm f) :
    ∃ f, left D S d f ∧ ¬bitOn D S f := by
  by_contra! h
  let a : Ink := (0,1)
  let p (f : OrbitFace D.toRotationSystem) := if left D S d f then a else 0
  have same (u : G.Dart) (t : S.Adj u.fst u.snd) (n : u.edge ≠ d.edge) :
      p (face D u) = p (face D u.symm) := by
    have n' : u.symm.edge ≠ d.edge := fun z => n (Sym2.eq_swap.trans z)
    have iff : left D S d (face D u) ↔ left D S d (face D u.symm) :=
      ⟨fun b => .step u t n b,fun b => .step u.symm t.symm n' b⟩
    unfold p
    rw [iff]
  have ok (f) (v : p f ≠ 0) : bitOn D S f :=
    h f (Classical.byContradiction fun n => v (ite_eq_right n))
  have eq := (jump D S d m p same).symm.trans (cancelOn D S p ok)
  have first : p (face D d) = a := ite_eq_left (show left D S d (face D d) from .start)
  have last : p (face D d.symm) = 0 := ite_eq_right fun k => split _ k .start
  change p (face D d) + p (face D d.symm) = 0 at eq
  rw [first,last,add_zero] at eq
  exact (by decide +kernel : (0,1) ≠ (0:Ink)) eq

end FaceCut

namespace Belt
open FaceCut

/-- A chain must run to a different long face on each side. Both
branches are in the same dual graph of attainable marks. -/
def Span (F : SimpleGraph V) (d : G.Dart) :=
  (∀ f, left D (marks G F) d f → ¬left D (marks G F) d.symm f) ∧
  ∃ a b, a ≠ b ∧ 7 ≤ ShortFaces.size D.toRotationSystem a ∧
    7 ≤ ShortFaces.size D.toRotationSystem b ∧
    left D (marks G F) d a ∧ left D (marks G F) d.symm b

include sphere in
theorem span (g : Geometry G) (d : G.Dart)
    (m : Site G F d.fst d.snd) (path : shore G F d.fst d.snd)
    (no : ¬Success G F) : Span D F d := by
  have split := FaceCut.disjoint D sphere g d (S := marks G F) m path
  have large (f) (n : ¬bitOn D (marks G F) f) : 7 ≤ ShortFaces.size D.toRotationSystem f :=
    Nat.le_of_not_gt fun l => n (bit_on D sphere g no f (fun _ _ _ => by omega))
  obtain ⟨a,u,r⟩ := end_face D d m split
  obtain ⟨b,v,s⟩ := end_face D (S := marks G F) d.symm
    (show (marks G F).Adj d.fst d.snd from m).symm (fun f y x => split f x y)
  exact ⟨split,a,b,fun t => split a u (t.symm ▸ v),large a r,large b s,u,v⟩

include sphere in
/-- No upper bound on the exceptional face. Faces outside the two
branches of dual reachability are unrestricted. -/
theorem one_large (g : Geometry G) (d : G.Dart) (m : Site G F d.fst d.snd)
    (path : shore G F d.fst d.snd)
    (cap : ∀ a b, left D (marks G F) d a → left D (marks G F) d.symm b →
      7 ≤ ShortFaces.size D.toRotationSystem a →
      7 ≤ ShortFaces.size D.toRotationSystem b → a = b) : Success G F := by
  by_contra no
  obtain ⟨_,a,b,t,h,k,u,v⟩ := span D sphere g d m path no
  exact t (cap a b u v h k)

include sphere in
theorem dichotomy (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    (d : G.Dart) (p : Partner G F H d.fst d.snd) :
    Success G F ∨ Barrier G F d.fst d.snd ∨ Span D F d := by
  by_cases no : Success G F
  · exact .inl no
  by_cases path : shore G F d.fst d.snd
  · exact .inr (.inr (span D sphere g d ⟨H,p⟩ path no))
  exact .inr (.inl ⟨path,count_marks p path,five g internal.1 p path,
    alternatives g internal p path⟩)

/-- For every edge of a least obstruction the two matchings exist.
The cut or the two long faces are necessary for *each* choice of
retained matching, with no global upper bound on face size. -/
theorem of_minimal_general (sm : GraphBackedVertexMinimalTaitCounterexample D)
    (d : G.Dart) :
    (∃ F H, Partner G F H d.fst d.snd) ∧
    ∀ F H, Partner G F H d.fst d.snd →
      Barrier G F d.fst d.snd ∨ Span D F d := by
  have g := geometry_of_minimal D sm
  have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  obtain ⟨_,s⟩ := single_of_minimal D sm d.adj
  obtain ⟨_,_,u⟩ := s.equalize g nt
  refine ⟨u.partners g,?_⟩
  intro F H p
  have k := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample D sm
  rcases dichotomy D sm.toBridgelessSphericalCubicMapData g k d p with v|v
  · exact (nt (v.colour g)).elim
  exact v

end Belt
end
end FourColor.Augment.Local
