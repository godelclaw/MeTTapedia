import MettapediaFourColor.LocalPortRegionRepaint

/-!
# Which sets of faces can be made zero together?

A face asks its entire region for one bit. Two requests in the same
region must agree. The region of the marked edge is fixed. With the
two opposite corners included, these are all the constraints.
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

variable {S : Set (Face D)}

structure Consistent (F : SimpleGraph V) (d : K.Dart) (B : Face D → F2)
    (S : Set (Face D)) : Prop where
  fixed : ∀ u ∈ S, (seams D F).Reachable (left D d) u → B u = 0
  agree : ∀ u ∈ S, ∀ v ∈ S, (seams D F).Reachable u v → B u = B v

def choices (F : SimpleGraph V) (B : Face D → F2) (S : Set (Face D)) (u : Face D) : F2 :=
  if ∃ v ∈ S, (seams D F).Reachable u v ∧ B v = 1 then 1 else 0

theorem uniform (F : SimpleGraph V) (B : Face D → F2) (S : Set (Face D))
    (p : (seams D F).Reachable u v) : choices F B S u = choices F B S v := by
  have eq (w : Face D) : (seams D F).Reachable u w ↔ (seams D F).Reachable v w :=
    ⟨fun h => p.symm.trans h,fun h => p.trans h⟩
  simp only [choices,eq]

theorem Consistent.answers (h : Consistent F d B S) (a : u ∈ S) :
    choices F B S u = B u := by
  unfold choices
  split
  · next b =>
      obtain ⟨v,e,p,f⟩ := b
      exact f.symm.trans (h.agree _ e _ a p.symm)
  next b =>
    exact (show ∀ x : F2, x ≠ 1 → 0 = x by decide) _ fun z => b ⟨u,a,.refl _,z⟩

include sphere g in
theorem Consistent.change (h : Consistent F d B S) (p : Sheet D F d N B)
    (l : tip D d ∈ S) (r : tip D d.symm ∈ S) : Change D F d (choices F B S) := by
  refine ⟨fun _ _ => uniform _ _ _,?_,(h.answers l).trans (p.low sphere g),
    (h.answers r).trans (p.reverse.low sphere g)⟩
  apply ite_eq_right
  rintro ⟨u,a,b,c⟩
  exact zero_ne_one ((h.fixed _ a b).symm.trans c)

include sphere g in
theorem together (p : Sheet D F d N B) (l : tip D d ∈ S) (r : tip D d.symm ∈ S) :
    Consistent F d B S ↔ ∃ M E, Sheet D F d M E ∧ ∀ u ∈ S, E u = 0 := by
  constructor
  · intro h
    have q := (h.change sphere g p l r).repaint sphere g p
    refine ⟨_,_,q,fun u t => ?_⟩
    rw [Pi.add_apply,h.answers t]
    exact (show ∀ b : F2, b+b = 0 by decide) _
  rintro ⟨M,E,q,z⟩
  have a := p.difference sphere g q
  constructor
  · intro u e c
    have eq := (a.constant c).symm.trans a.base
    rwa [Pi.add_apply,z u e,add_zero] at eq
  intro u e v f c
  have eq := p.relative q c
  rwa [z u e,z v f,add_zero,add_zero] at eq

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
