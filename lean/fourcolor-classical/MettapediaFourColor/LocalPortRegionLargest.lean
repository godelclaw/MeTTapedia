import MettapediaFourColor.LocalPortRegionRoute

/-!
# When all individually possible zeroes work together

Only three regions are pinned, those meeting the mark or either of its
two opposite corners. Every other region can flip. If all those other
regions are single faces, set them all to zero. This single choice then
contains the zero faces of every partner, without any bound on their
number.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Bank
variable {d : K.Dart} {B E J : Face D → F2} {u v : Face D} {N : SimpleGraph V}

def PinnedAt (D : Data K) (F : SimpleGraph V) (d : K.Dart) (u : Face D) :=
  (seams D F).Reachable (left D d) u ∨
    (seams D F).Reachable (tip D d) u ∨ (seams D F).Reachable (tip D d.symm) u

def Separate (D : Data K) (F : SimpleGraph V) (d : K.Dart) :=
  ∀ ⦃u v⦄, ¬ PinnedAt D F d u → (seams D F).Reachable u v → u = v

def Largest (D : Data K) (F : SimpleGraph V) (d : K.Dart) (B : Face D → F2) :=
  ∀ ⦃M E⦄, Sheet D F d M E → ∀ u, E u = 0 → B u = 0

theorem PinnedAt.along (h : PinnedAt D F d u) (p : (seams D F).Reachable u v) :
    PinnedAt D F d v :=
  h.imp (·.trans p) fun b => b.imp (·.trans p) (·.trans p)

theorem Change.fixed (h : Change D F d J) (p : PinnedAt D F d u) : J u = 0 := by
  rcases p with a|a|a
  · exact (h.constant a).symm.trans h.base
  · exact (h.constant a).symm.trans h.first
  exact (h.constant a).symm.trans h.second

include sphere g in
theorem Sheet.fixed (h : Sheet D F d N B) (k : Sheet D F d H E) (p : PinnedAt D F d u) :
    B u = E u :=
  (show ∀ x y : F2, x+y = 0 → x = y by decide) _ _ ((h.difference sphere g k).fixed p)

include sphere g in
theorem Separate.maximize (r : Separate D F d) (h : Sheet D F d N B) :
    ∃ M E, Sheet D F d M E ∧ Largest D F d E := by
  let S := {u | ∃ M E, Sheet D F d M E ∧ E u = 0}
  have c : Consistent F d B S := by
    constructor
    · rintro u ⟨_,_,p,z⟩ a
      exact (h.fixed sphere g p (.inl a)).trans z
    rintro u ⟨_,_,p,z⟩ v ⟨_,_,q,y⟩ a
    by_cases b : PinnedAt D F d u
    · exact ((h.fixed sphere g p b).trans z).trans
        ((h.fixed sphere g q (b.along a)).trans y).symm
    rw [r b a]
  have l : tip D d ∈ S := ⟨_,_,h,h.low sphere g⟩
  have t : tip D d.symm ∈ S := ⟨_,_,h,h.reverse.low sphere g⟩
  obtain ⟨M,E,p,z⟩ := (together sphere g h l t).mp c
  exact ⟨M,E,p,fun _ _ q u a => z u ⟨_,_,q,a⟩⟩

theorem Separate.of_edges
    (h : ∀ e : K.Dart, F.Adj e.fst e.snd → PinnedAt D F d (left D e)) :
    Separate D F d := by
  intro u v a p
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨_,b,t,rfl,rfl⟩ := e
    exact (a (ih.symm ▸ h b t)).elim

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
