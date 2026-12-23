import MettapediaFourColor.LocalCapWindowFace
import MettapediaFourColor.LocalTwinReturn

/-!
# An unconditional test at a pentagon

For a fixed initial pair, failure of both exchanges forces a third face
for every choice of connected sides, including the two starting cycles.
The face can depend on the sides. The theorem applies with arbitrary
large faces and also when deleting all sites leaves the ends connected.
The four edges supplied by a square need not themselves be sites.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
open GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) {d : G.Dart} {S T : V → Prop}
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def Window (d : G.Dart) (S T : V → Prop) :=
  ∃ f, f ≠ face D d ∧ f ≠ face D d.symm ∧ SquareOn D S T f

include sphere in
theorem oriented_of_touch {x y : V} (g : Geometry G) (p : Partner G F H x y)
    (ends : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (a : ∃ i, (G \ F).Reachable x i ∧ (G \ H).Reachable y i)
    (b : ∃ i, (G \ H).Reachable x i ∧ (G \ F).Reachable y i)
    (s : Side G F x y S) (t : Side G H x y T) :
    Window D d S T := by
  obtain ⟨f,r,w⟩ := first_entry_of_touch D sphere g p a s t (face D d.symm)
  by_cases l : f = face D d
  · subst f
    obtain ⟨h,u,z⟩ := first_entry_of_touch D sphere g p.symm b t s (face D d.symm)
    have v : h ≠ face D d := by
      rintro rfl
      exact (third D p s t len ends w).2 (third D p.symm t s len ends z).1
    exact ⟨h,v,u,(square_on D p.symm ends t s v u z).swap D⟩
  exact ⟨f,l,r,square_on D p ends s t l r w⟩

include sphere in
theorem oriented {x y : V} (g : Geometry G) (p : Partner G F H x y)
    (ends : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (a : ¬Success G F) (b : ¬Success G H)
    (s : Side G F x y S) (t : Side G H x y T) :
    Window D d S T := by
  have five : Five G x y := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact facial_five D d len
    exact (facial_five D d len).rev
  exact oriented_of_touch D sphere g p ends len (five.touch g p a) (five.touch g p.symm b) s t

include sphere in
theorem window (g : Geometry G) (p : Partner G F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (a : ¬Success G F) (b : ¬Success G H)
    (s : Side G F d.fst d.snd S) (t : Side G H d.fst d.snd T) :
    Window D d S T :=
  oriented D sphere g p (.inl ⟨rfl,rfl⟩) len a b s t

include sphere in
theorem reverse_window (g : Geometry G) (p : Partner G F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (a : ¬Success G F) (b : ¬Success G H)
    (s : Side G F d.snd d.fst S) (t : Side G H d.snd d.fst T) :
    Window D d S T :=
  oriented D sphere g p.rev (.inr ⟨rfl,rfl⟩) len a b s t

def CycleWindow (d : G.Dart) (F H : SimpleGraph V) :=
  Window D d ((G \ F).Reachable d.fst) ((G \ H).Reachable d.fst)

include sphere in
theorem cycles (g : Geometry G) (p : Partner G F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (a : ¬Success G F) (b : ¬Success G H) : CycleWindow D d F H := by
  have nf : ¬(G \ F).Reachable d.fst d.snd := fun l => a ⟨_,_,_,p,.here l⟩
  have nh : ¬(G \ H).Reachable d.fst d.snd := fun l => b ⟨_,_,_,p.symm,.here l⟩
  exact window D sphere g p len a b (Side.cycle nf) (Side.cycle nh)

include sphere in
theorem improve_of_no_window (g : Geometry G) {q : V → F2} {U : Finset V}
    (state : Narrow G q U) (p : Partner G F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (avoid : ¬CycleWindow D d F H) : ∃ r, Better G q r := by
  apply gain_of_tait g state
  by_cases a : Success G F
  · exact a.colour g
  by_cases b : Success G H
  · exact b.colour g
  exact (avoid (cycles D sphere g p len a b)).elim

def Windowed (f : OrbitFace D.toRotationSystem) :=
  ShortFaces.Good D.toRotationSystem f ∧
  ∃ d : G.Dart, face D d = f ∧ ShortFaces.size D.toRotationSystem (face D d.symm) ≤ 6 ∧
    (∃ F H, Partner G F H d.fst d.snd) ∧
    ∀ F H, Partner G F H d.fst d.snd →
      Contact.FourWays D F H d ∧ Obstruction D F H d ∧ CycleWindow D d F H ∧
      (∀ S T, Side G F d.fst d.snd S → Side G H d.fst d.snd T → Window D d S T) ∧
      (∀ S T, Side G F d.snd d.fst S → Side G H d.snd d.fst T → Window D d S T)

theorem windowed_twelve (sm : GraphBackedVertexMinimalTaitCounterexample D) :
    12 ≤ (Finset.univ.filter (Windowed D)).card := by
  have g := geometry_of_minimal D sm
  have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  have sph := sm.toBridgelessSphericalCubicMapData
  apply le_trans (constrained_twelve D sm)
  apply Finset.card_le_card
  intro f h
  obtain ⟨good,d,e,opp,u,v⟩ := (Finset.mem_filter.mp h).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,d,e,opp,u,fun F H p => ?_⟩
  have len : ShortFaces.size D.toRotationSystem (face D d) = 5 := by
    rw [e]; exact good.1
  have no (M : SimpleGraph V) (w : Success G M) := nt (w.colour g)
  exact ⟨(v _ _ p).1,(v _ _ p).2,cycles D sph g p len (no _) (no _),
    fun _ _ => window D sph g p len (no _) (no _),
    fun _ _ => reverse_window D sph g p len (no _) (no _)⟩

end
end FourColor.Augment.Local.Cap

namespace FourColor.Augment.Local.TwinCut
open Belt
theorem actual_window :
    Cap.CycleWindow chart.data marked (field 0) (field 1) ∧
    ¬Success graph (field 0) ∧ ¬Success graph (field 1) :=
  ⟨Cap.cycles chart.data spherical geometry input pentagon (exact_two 0).1 (exact_two 1).1,
    (exact_two 0).1,(exact_two 1).1⟩
end FourColor.Augment.Local.TwinCut
