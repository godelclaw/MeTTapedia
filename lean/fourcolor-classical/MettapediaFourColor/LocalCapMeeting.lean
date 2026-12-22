import MettapediaFourColor.LocalCapSupply

/-!
# Where the two cuts must meet

At a pentagon, a failed exchange forces a vertex on opposite shores
of the two cuts. The boundary of this region consists of two kinds
of edges. Each kind alone is a proper part of a minimal cut. Some
face must therefore see a change from one kind to the other.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y : V}

def inside (A : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj i j := A.Adj i j ∧ P i ∧ P j
  symm := by
    constructor
    exact fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by
    constructor
    exact fun _ h => h.1.ne rfl

abbrev lower (G F H : SimpleGraph V) (x : V) :=
  inside (marks G F) (fun v => ¬shore G H x v)

abbrev upper (G F H : SimpleGraph V) (x : V) :=
  inside (marks G H) (shore G F x)

variable [Fintype V] [DecidableRel G.Adj]

theorem Five.touch (five : Five G x y) (g : Geometry G)
    (p : Partner G F H x y) (no : ¬Success G F) :
    ∃ i, (G \ F).Reachable x i ∧ (G \ H).Reachable y i := by
  by_contra! h
  exact no (five.exchange_of_disjoint g p h)

theorem lower_edge (g : Geometry G) (p : Partner G F H x y) (five : Five G x y)
    (no : ¬Success G F) (a : ¬shore G F x y) (b : ¬shore G H x y) :
    ∃ i j, (lower G F H x).Adj i j := by
  obtain ⟨i,u,v⟩ := five.touch g p no
  by_contra! h
  have side (j : V) (t : (G \ H).Reachable y j) : ¬shore G H x j :=
    fun z => b (z.trans (t.mono keep).symm)
  suffices ∀ j, (G \ H).Reachable y j → ¬shore G F x j from this i v (u.mono keep)
  intro j w
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact a
  | @tail j k t e ih =>
    have t' := (reachable_iff_reflTransGen _ _).mpr t
    intro z
    exact h j k ⟨(cut p a e.1).mpr (fun f => ih (f.mpr z)),side j t',
      side k (t'.trans e.reachable)⟩

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
/-- Normalize the face potential to zero on one arbitrary exceptional
face. Cancellation then needs no hypothesis at that face. -/
theorem separates_except (g : Geometry G) {A : SimpleGraph V}
    (omitted : OrbitFace D.toRotationSystem) (bits : ∀ f, f ≠ omitted → bitOn D A f)
    {i j : V} (e : G.Adj i j) (m : A.Adj i j) : ¬(G \ A).Reachable i j := by
  intro path
  obtain ⟨p,hp⟩ := jump_field D A sphere g e path
  let d : G.Dart := ⟨(i,j),e⟩
  let q (f) := p f + p omitted
  have zero : q omitted = 0 := ink_twice _
  have ok (f) (v : q f ≠ 0) : bitOn D A f := bits f (fun w => v (w.symm ▸ zero))
  have h := jump D A d m q (fun u t n => congrArg (· + p omitted) ((hp u t).mpr n))
  rw [cancelOn D A q ok,eq_comm,ink_zero] at h
  exact (hp d m).mp (add_right_cancel h) rfl

include sphere in
theorem failed_bit (g : Geometry G) (p : Partner G F H x y) (a : ¬shore G F x y)
    {A : SimpleGraph V} (small : A ≤ marks G F) (skip : ¬A.Adj x y)
    {i j : V} (e : A.Adj i j) (omitted : OrbitFace D.toRotationSystem) :
    ∃ f, f ≠ omitted ∧ ¬bitOn D A f := by
  by_contra! h
  have s : Site G F i j := small e
  obtain ⟨K,q⟩ := s
  apply separates_except D sphere g omitted h q.edge e
  have mid : (G \ A).Reachable x y := (show (G \ A).Adj x y from ⟨p.edge,skip⟩).reachable
  have lift : G \ F ≤ G \ A := fun _ _ z => ⟨z.1,fun t => z.2 (Belt.sub (small t))⟩
  obtain ⟨_,⟨u,v⟩|⟨u,v⟩⟩ := p.link (fun t => a (t.mono keep)) q
  · exact (((u.mono lift).symm).trans mid).trans (v.mono lift)
  exact (((v.mono lift).symm).trans mid.symm).trans (u.mono lift)

def Meets (A : SimpleGraph V) (f : OrbitFace D.toRotationSystem) :=
  ∃ d ∈ orbitFaceDarts D.toRotationSystem f, A.Adj d.fst d.snd

theorem sees {A : SimpleGraph V} {f} (h : ¬bitOn D A f) : Meets D A f := by
  by_contra n
  exact h ⟨fun _ => False,fun d u =>
    iff_of_false (fun a => n ⟨d,u,a⟩) (fun t => t Iff.rfl)⟩

theorem missing {A : SimpleGraph V} (p : Partner G F H x y) (a : ¬shore G F x y)
    (small : A ≤ marks G F) {f} (h : ¬bitOn D A f) : Meets D (marks G F \ A) f := by
  by_contra n
  apply h
  refine ⟨shore G F x, fun d u => ?_⟩
  rw [← cut p a d.adj]
  exact ⟨fun z => small z, fun z => Classical.byContradiction fun t => n ⟨d,u,z,t⟩⟩

private theorem split_label (s r j l : Prop) :
    (¬ ((¬ (s ↔ r)) ↔ ¬ (j ↔ l))) ↔ ¬ ((s ↔ j) ↔ (r ↔ l)) := by
  by_cases a : s <;> by_cases b : r <;> by_cases c : j <;> by_cases d : l <;>
    simp [a,b,c,d]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A common edge changes both shore bits together. Everywhere else
at most one bit changes. -/
theorem corner [Finite V] (p : Partner G F H x y) (a : ¬shore G F x y) (b : ¬shore G H x y)
    (i j : V) (e : G.Adj i j) :
    (lower G F H x).Adj i j ↔
      ¬ ((upper G F H x).Adj i j ↔
        ¬ ((shore G F x i ∧ ¬shore G H x i) ↔ (shore G F x j ∧ ¬shore G H x j))) := by
  have simultaneous (l : Site G F i j) (r : Site G H i j) :
      (shore G F x i ↔ shore G H x i) ∧ (shore G F x j ↔ shore G H x j) := by
    have eq := (p.shared i j).mp ⟨Belt.sub l,Belt.sub r⟩
    have start := iff_of_true (show shore G F x x from .refl _) (show shore G H x x from .refl _)
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨start,iff_of_false a b⟩
    exact ⟨iff_of_false a b,start⟩
  change (Site G F i j ∧ ¬shore G H x i ∧ ¬shore G H x j) ↔
    ¬ ((Site G H i j ∧ shore G F x i ∧ shore G F x j) ↔ _)
  rw [cut p a e,cut p.symm b e] at simultaneous ⊢
  by_cases u : shore G F x i <;> by_cases v : shore G F x j <;>
    by_cases w : shore G H x i <;> by_cases z : shore G H x j <;>
    simp_all

theorem other_bit (p : Partner G F H x y) (a : ¬shore G F x y) (b : ¬shore G H x y)
    {f} (h : ¬bitOn D (lower G F H x) f) : ¬bitOn D (upper G F H x) f := by
  rintro ⟨t,k⟩
  apply h
  let W (v : V) := shore G F x v ∧ ¬shore G H x v
  refine ⟨fun i => (t i ↔ W i),fun d u => ?_⟩
  rw [corner p a b _ _ d.adj,k d u]
  exact split_label (t d.fst) (t d.snd) (W d.fst) (W d.snd)

def Crossing (F H : SimpleGraph V) (x : V) (f : OrbitFace D.toRotationSystem) :=
  ¬bitOn D (lower G F H x) f ∧ ¬bitOn D (upper G F H x) f ∧
  Meets D (lower G F H x) f ∧ Meets D (upper G F H x) f ∧
  Meets D (marks G F \ lower G F H x) f ∧ Meets D (marks G H \ upper G F H x) f

include sphere in
theorem crossing_face (g : Geometry G) (p : Partner G F H x y) (five : Five G x y)
    (no : ¬Success G F) (a : ¬shore G F x y) (b : ¬shore G H x y) :
    ∀ omitted, ∃ f, f ≠ omitted ∧ Crossing D F H x f := by
  intro omitted
  obtain ⟨i,j,e⟩ := lower_edge g p five no a b
  have left : lower G F H x ≤ marks G F := fun _ _ h => h.1
  have right : upper G F H x ≤ marks G H := fun _ _ h => h.1
  obtain ⟨f,ne,l⟩ := failed_bit D sphere g p a left (fun t => t.2.1 (.refl _)) e omitted
  have r := other_bit D p a b l
  exact ⟨f,ne,l,r,sees D l,sees D r,missing D p a left l,missing D p.symm b right r⟩

end
end FourColor.Augment.Local.Cap
