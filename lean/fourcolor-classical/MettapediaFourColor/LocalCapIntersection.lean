import MettapediaFourColor.LocalCapWindowSupply

/-!
# Two intersections decide all connected choices of sides

Take two perfect matchings sharing only xy on a pentagon. If the
x-component outside the first matching misses the y-component outside
the second, remove that y-component and take the part still connected
to x. This gives nested sides, so no face can show all four transitions.
The opposite crossing gives the symmetric test. In the other direction,
two intersections supply the two first-entry walks for every labelling.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y : V} {S T : V → Prop}

def Touch (G F H : SimpleGraph V) (x y : V) :=
  ∃ i, (G \ F).Reachable x i ∧ (G \ H).Reachable y i

def Crossed (G F H : SimpleGraph V) (x y : V) :=
  Touch G F H x y ∧ Touch G H F x y

theorem Touch.flip (h : Touch G F H x y) : Touch G H F y x := by
  obtain ⟨i,u,v⟩ := h
  exact ⟨i,v,u⟩

/-- Delete the component of y outside H, then take the part still connected to x. -/
def largest (G H : SimpleGraph V) (x y : V) :=
  (inside G (fun i => ¬(G \ H).Reachable y i)).Reachable x

theorem Side.closed (s : Side G H x y S) {i j : V} (hi : S i)
    (w : (G \ H).Reachable i j) : S j := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact hi
  | tail _ e ih => exact (s.holds e).mp ih

theorem Side.sub_largest (s : Side G H x y S) (i : V) (hi : S i) :
    largest G H x y i := by
  have out (j : V) (hj : S j) : ¬(G \ H).Reachable y j :=
    fun r => s.stop (s.closed hj r.symm)
  have incl : inside G S ≤ inside G (fun j => ¬(G \ H).Reachable y j) :=
    fun _ _ e => ⟨e.1,out _ e.2.1,out _ e.2.2⟩
  exact (s.path i hi).mono incl

theorem Side.largest (n : ¬(G \ H).Reachable x y) :
    Side G H x y (Cap.largest G H x y) := by
  let A := inside G (fun i => ¬(G \ H).Reachable y i)
  have out {i} (h : A.Reachable x i) : ¬(G \ H).Reachable y i := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun e => n e.symm
    | tail _ e _ => exact e.2.2
  have step {i j} (r : A.Reachable x i) (e : (G \ H).Adj i j) : A.Reachable x j :=
    r.trans (Adj.reachable (G := A) ⟨e.1,out r,fun k => out r (k.trans e.symm.reachable)⟩)
  refine ⟨.refl _,fun l => out l (.refl _),?_,?_⟩
  · intro i j e diff
    by_contra off
    have a : (G \ H).Adj i j := ⟨e,off⟩
    exact diff ⟨fun h => step h a,fun h => step h a.symm⟩
  intro i w
  change A.Reachable x i at w
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact .refl _
  | @tail a b t e ih =>
    have u := (reachable_iff_reflTransGen _ _).mpr t
    exact ih.trans (Adj.reachable (G := inside G (A.Reachable x)) ⟨e.1,u,u.trans e.reachable⟩)

/-- Missing contact produces an explicit pair of nested sides in any graph. -/
theorem nested_of_miss (no : ¬Touch G F H x y) :
    Side G F x y ((G \ F).Reachable x) ∧ Side G H x y (largest G H x y) ∧
    ∀ i, (G \ F).Reachable x i → largest G H x y i := by
  have s := Side.cycle (show ¬(G \ F).Reachable x y from fun e => no ⟨y,e,.refl _⟩)
  have out (i) (hi : (G \ F).Reachable x i) : ¬(G \ H).Reachable y i :=
    fun r => no ⟨i,hi,r⟩
  have incl : inside G ((G \ F).Reachable x) ≤ inside G (fun j => ¬(G \ H).Reachable y j) :=
    fun _ _ e => ⟨e.1,out _ e.2.1,out _ e.2.2⟩
  exact ⟨s,Side.largest (fun h => no ⟨x,.refl _,h.symm⟩),fun i hi => (s.path i hi).mono incl⟩

theorem touch_iff_no_nesting :
    Touch G F H x y ↔
      ∀ S T, Side G F x y S → Side G H x y T → ¬∀ i, S i → T i := by
  constructor
  · rintro ⟨i,u,v⟩ S T s t sub
    exact t.stop (t.closed (sub i (s.closed s.start u)) v.symm)
  intro w
  by_contra no
  obtain ⟨s,t,sub⟩ := nested_of_miss no
  exact w _ _ s t sub

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (D : Data G)
  {d : G.Dart} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

theorem SquareOn.not_nested {f} (w : SquareOn D S T f) :
    ¬∀ i, S i → T i := by
  intro sub
  obtain ⟨u,_,_,diff,l,r⟩ := w.1
  exact diff (iff_of_false (fun a => l (sub _ a)) (fun b => r (sub _ b)))

def AllWindows (d : G.Dart) (F H : SimpleGraph V) (x y : V) :=
  ∀ S T, Side G F x y S → Side G H x y T → Window D d S T

theorem AllWindows.crossed (w : AllWindows D d F H x y) : Crossed G F H x y := by
  constructor
  · by_contra no
    obtain ⟨s,t,sub⟩ := nested_of_miss no
    obtain ⟨_,_,_,q⟩ := w _ _ s t
    exact q.not_nested D sub
  by_contra no
  obtain ⟨t,s,sub⟩ := nested_of_miss no
  obtain ⟨_,_,_,q⟩ := w _ _ s t
  exact (q.swap D).not_nested D sub

include sphere in
/-- This also covers the vacuous case when one complement connects the
two ends. Then both intersections already hold at the marked vertices. -/
theorem allWindows_iff (g : Geometry G) (p : Partner G F H x y)
    (ends : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5) :
    AllWindows D d F H x y ↔ Crossed G F H x y :=
  ⟨fun h => h.crossed D,fun h _ _ => oriented_of_touch D sphere g p ends len h.1 h.2⟩

omit [DecidableEq V] in
theorem Five.crossed_of_failure (five : Five G x y) (g : Geometry G)
    (p : Partner G F H x y) (no : ¬Success G F) : Crossed G F H x y :=
  ⟨five.touch g p no,Touch.flip (five.rev.touch g p.rev no)⟩

omit [DecidableEq V] in
/-- The two finishes may use different marks and give different colourings. -/
theorem Five.both_finish (five : Five G x y) (g : Geometry G)
    (p : Partner G F H x y) (miss : ¬Crossed G F H x y) :
    Success G F ∧ Success G H := by
  constructor
  · exact Classical.byContradiction fun no => miss (five.crossed_of_failure g p no)
  exact Classical.byContradiction fun no =>
    miss (And.symm (five.crossed_of_failure g p.symm no))

include sphere in
theorem finish_of_missing_window (g : Geometry G) (p : Partner G F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (miss : ¬AllWindows D d F H d.fst d.snd) : Success G F ∧ Success G H :=
  (facial_five D d len).both_finish g p
    (fun h => miss ((allWindows_iff D sphere g p (.inl ⟨rfl,rfl⟩) len).mpr h))

end
end FourColor.Augment.Local.Cap
