import MettapediaFourColor.LocalPortRegionShortcut
import MettapediaFourColor.LocalPortRegionFence

/-!
# Normalized signs for the second matching

Across F the signs disagree, except at the mark. The two faces at
the mark have sign one and the two opposite corners have sign zero.
Thus any two sign assignments differ by a constant on each F-region.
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

def tip (D : Data K) (d : K.Dart) := corner D d.fst d.snd d.adj

structure Sheet (D : Data K) (F : SimpleGraph V) (d : K.Dart) (N : SimpleGraph V)
    (B : Face D → F2) : Prop where
  partner : Partner K F N d.fst d.snd
  read : ∀ a : K.Dart, N.Adj a.fst a.snd ↔ B (left D a) = B (outer D a)
  base : B (left D d) = 1

include sphere g in
theorem sheet (q : Partner K F N d.fst d.snd) : ∃ B, Sheet D F d N B := by
  obtain ⟨p,h⟩ := FaceCut.integrate D sphere g (q.second.off g (1,0))
  refine ⟨fun u => (p u).1 + (p (left D d)).1 + 1,q,fun a => ?_,?_⟩
  · have eq : (p (left D a)).1 + (p (outer D a)).1 =
        if N.Adj a.fst a.snd then 0 else 1 := by
      have t := congrArg Prod.fst (h a)
      rw [inkOff] at t
      simp only [mem_edgeSet] at t
      by_cases z : N.Adj a.fst a.snd
      · rw [ite_eq_left z] at t ⊢
        exact t
      rw [ite_eq_right z] at t ⊢
      exact t
    rw [add_left_inj,add_left_inj]
    by_cases b : N.Adj a.fst a.snd
    · rw [ite_eq_left b] at eq
      exact iff_of_true b ((show ∀ x y : F2, x+y = 0 → x = y by decide) _ _ eq)
    rw [ite_eq_right b] at eq
    exact iff_of_false b ((show ∀ x y : F2, x+y = 1 → x ≠ y by decide) _ _ eq)
  exact (show ∀ x : F2, x+x+1 = 1 by decide) _

theorem Sheet.reverse (h : Sheet D F d N B) : Sheet D F d.symm N B :=
  ⟨h.partner.rev,h.read,((h.read d).mp h.partner.mark.2).symm.trans h.base⟩

include sphere g in
theorem Sheet.low (h : Sheet D F d N B) : B (tip D d) = 0 := by
  have r := around_rho D sphere g
  let z := back (around D) d.fst d.snd
  have e : K.Adj d.fst z := r.near (r.near d.adj)
  have no : ¬ N.Adj d.fst z := fun a =>
    (r.three g d.adj).1 (h.partner.second.unique a h.partner.mark.2)
  have diff := mt (h.read ⟨(_,z),e⟩).mpr no
  have eq : outer D ⟨(_,z),e⟩ = left D d := by
    refine (rotated D e).symm.trans ?_
    exact congrArg (left D) (Dart.ext _ _ (Prod.ext rfl (r.three g d.adj).2.2))
  rw [eq,h.base] at diff
  exact (show ∀ x : F2, x ≠ 1 → x = 0 by decide) _ diff

theorem Sheet.relative (h : Sheet D F d N B) (k : Sheet D F d H E)
    (c : (seams D F).Reachable u v) : B u + E u = B v + E v := by
  rw [reachable_iff_reflTransGen] at c
  induction c with
  | refl => rfl
  | tail _ a ih =>
    refine ih.trans ?_
    obtain ⟨_,e,t,rfl,rfl⟩ := a
    have same := (h.read e).symm.trans ((and_iff_right t).symm.trans
      ((h.partner.shared _ _).trans (((k.partner.shared _ _).symm.trans
        (and_iff_right t)).trans (k.read e))))
    exact (show ∀ i j x y : F2, (i = j ↔ x = y) → i+x = j+y by decide)
      _ _ _ _ same

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
