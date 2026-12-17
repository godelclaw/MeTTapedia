import MettapediaFourColor.LayerCylinder
import MettapediaFourColor.LayerConsumers
import MettapediaFourColor.HingeRecognition

/-! # Transporting layer sources from a rotation match

The test starts from each possible image of one directed edge. It allows
a global reversal. The input need carry neither vertex labels from the
template nor colour data.
-/
namespace FourColor.Layer
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open IndexedDiskReflection RotationMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (R : RotationSystem.{0, 0, 0} V E) (S : RotationSystem.{0, 0, 0} W F)
  (g : EulerianSphere.Geometry R) (j : EulerianSphere.Geometry S)

def detects : Bool :=
  decide (roots R S ≠ ∅) || decide (roots (reflect R) S ≠ ∅)

include g j in
theorem detects_iff :
    detects R S = true ↔ ∃ e : R.D ≃ S.D, Aligned R S e ∨ Aligned (reflect R) S e := by
  rw [detects,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro (a|a)
    · obtain ⟨d,t⟩ := Finset.nonempty_iff_ne_empty.mpr a
      obtain ⟨e,h,_⟩ := (exact_root R S g j d).mp t
      exact ⟨e,.inl h⟩
    · obtain ⟨d,t⟩ := Finset.nonempty_iff_ne_empty.mpr a
      obtain ⟨e,h,_⟩ := (exact_root _ S (reflected R g) j d).mp t
      exact ⟨e,.inr h⟩
  · rintro ⟨e,h|h⟩
    · exact .inl (Finset.nonempty_iff_ne_empty.mp ⟨_,found R S h⟩)
    · exact .inr (Finset.nonempty_iff_ne_empty.mp ⟨_,found _ S h⟩)

include g j in
private theorem oriented (t : roots R S ≠ ∅) :
    Nonempty (SimpleGraph.Iso (rotationPrimalGraph R) (rotationPrimalGraph S)) := by
  obtain ⟨d,a⟩ := Finset.nonempty_iff_ne_empty.mpr t
  obtain ⟨e,h,_⟩ := (exact_root R S g j d).mp a
  obtain ⟨v,p⟩ := vertices R S g j h
  exact ⟨⟨v,fun {x y} => (adjacent R S h p x y).symm⟩⟩

include g j in
theorem matching (a : detects R S) :
    Nonempty (SimpleGraph.Iso (rotationPrimalGraph R) (rotationPrimalGraph S)) := by
  rw [detects,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at a
  exact a.elim (oriented R S g j) (oriented _ S (reflected R g) j)

include g j in
theorem recognized (simpR : Function.Injective R.endpoints)
    (simpS : Function.Injective S.endpoints) {h : W → ℕ}
    (good : Admissible (rotationPrimalGraph S) h) (a : detects R S) :
    ∃ i : SimpleGraph.Iso (rotationPrimalGraph R) (rotationPrimalGraph S),
      Admissible (rotationPrimalGraph R) (fun u => h (i u)) ∧
      Nonempty ((rotationPrimalGraph R).Coloring Mettapedia.GraphTheory.FourColor.Color) := by
  obtain ⟨i⟩ := matching R S g j a
  have sph := SimpleSphericalBacking.sphere R g simpR
  have b := invariant _ (SimpleSphericalBacking.sphere S j simpS) _ sph i.symm good
  obtain ⟨_,q,e⟩ := (test _ sph).mp b
  exact ⟨i,b,⟨colouring _ _ q e (fun _ => 0)⟩⟩

include g j in
/-- The profile is indexed on the model alone. The correspondence and
the input heights are obtained from the finite rotation test. -/
theorem profile_match (simpleR : Function.Injective R.endpoints)
    (simpleS : Function.Injective S.endpoints) {b : Profile}
    (e : W ≃ Fin b.n) (a : b.Reads (rotationPrimalGraph S) e) (ok : b.check)
    (hit : detects R S) :
    ∃ i : SimpleGraph.Iso (rotationPrimalGraph R) (rotationPrimalGraph S),
      Admissible (rotationPrimalGraph R) (fun u => Profile.height e (i u)) ∧
      Nonempty ((rotationPrimalGraph R).Coloring Mettapedia.GraphTheory.FourColor.Color) :=
  recognized R S g j simpleR simpleS (Profile.sound a ok) hit

include g in
theorem capped (simpR : Function.Injective R.endpoints)
    (k n : ℕ) (even : (n + 5) % 2 = 0)
    (a : detects R (CylinderHeawood.sphere k n)) :
    ∃ u : V, ∃ level : V → ℕ, (∀ v, level v = 0 ↔ v = u) ∧
      Admissible (rotationPrimalGraph R) level ∧
      Nonempty ((rotationPrimalGraph R).Coloring Mettapedia.GraphTheory.FourColor.Color) := by
  have geo := CylinderDarts.geometry k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.cyclic n)
  have simple := CylinderDarts.simple k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.no_two n)
  obtain ⟨i,b,c⟩ := recognized R _ g geo simpR simple (Cylinder.family k n even).1 a
  refine ⟨i.symm (.inr false),_,?_,b,c⟩
  intro v
  rw [Cylinder.zero]
  exact ⟨fun eq => by rw [← eq]; simp,fun eq => by rw [eq]; simp⟩

end
end FourColor.Layer
