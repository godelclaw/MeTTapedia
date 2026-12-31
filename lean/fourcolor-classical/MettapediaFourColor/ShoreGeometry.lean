import MettapediaFourColor.ShoreJoin
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring
import MettapediaFourColor.ReferencePalette

/-!
# Colouring the two contractions of a spherical triangulation

Contract one connected side with at least one edge. The faithful
quotient supplies a complete colouring of the other side and an
unused colour on its rim. Both orientations of the cut have the
same proof.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shores
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {K : Set W} {p q r : W → Ink} {a b c d : Ink}

open SimpleGraphDartRotation ExceptionalOverlap
open SingleClusterCarrier (carrier Dart Q)
open SingleClusterQuotient (quotient_eq quotient_inside)

def Inside (H : SimpleGraph W) (K : Set W) := ∃ i ∈ K, ∃ j ∈ K, H.Adj i j

structure Split (H : SimpleGraph W) (K : Set W) : Prop where
  left : (H.induce K).Connected
  right : (H.induce Kᶜ).Connected
  across : ∃ i ∈ K, ∃ j ∉ K, H.Adj i j
  first : Inside H K
  second : Inside H Kᶜ

theorem Split.turn (s : Split H K) : Split H Kᶜ := by
  obtain ⟨i,u,j,v,e⟩ := s.across
  have extend : ∀ L : Set W, L = K → (H.induce L).Connected := by
    rintro _ rfl
    exact s.left
  exact ⟨s.right,extend _ (compl_compl K),⟨j,v,i,by simpa,e.symm⟩,
    s.second,by simpa using s.first⟩

theorem Inside.descent [Finite W] (l : Inside H K) :
    Nat.card (Dart (G := H) K) < Nat.card H.Dart := by
  classical
  obtain ⟨i,u,j,v,e⟩ := l
  let d : H.Dart := ⟨(i,j),e⟩
  let : Fintype W := Fintype.ofFinite _
  let : Fintype H.Dart := Fintype.ofFinite _
  let : Fintype (Dart (G := H) K) := Fintype.ofFinite _
  have deleted : ¬ QuotientDartGeometry.keep (Q K) d := by
    change ¬ Q K i ≠ Q K j
    exact fun h => h ((quotient_inside K u).trans (quotient_inside K v).symm)
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := d) deleted

theorem outside (C : (H.map (Q K)).Coloring Color) :
    Side H Kᶜ (PhysicalKempeBoundary.palette ∘ C ∘ Q K)
      (PhysicalKempeBoundary.palette (C none)) := by
  have ok {i j} (u : i ∉ K) (e : H.Adj i j) :
      PhysicalKempeBoundary.palette (C (Q K i)) ≠ PhysicalKempeBoundary.palette (C (Q K j)) := by
    have ne : Q K i ≠ Q K j := fun eq =>
      ((quotient_eq K).mp eq).elim e.ne (fun h => u h.1)
    exact PhysicalKempeBoundary.palette.injective.ne
      (C.valid ⟨ne,i,j,e,rfl,rfl⟩)
  refine ⟨fun _ _ u _ e => ok u e,?_⟩
  intro i j u v e
  have t := ok u e
  rw [show Q K j = none from quotient_inside K (by simpa using v)] at t
  exact t

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
  (R : Data H) (tri : Triangular R) (sphere : SphericalSixStarSupply.Sphere H R)

include sphere in
theorem smaller (s : Split H K) :
    Hypermap.PlanarBridgelessPlainPrecubic (carrier R tri K).dual ∧
    Nat.card (Dart (G := H) K) < Nat.card H.Dart := by
  have planar := (SingleClusterCarrier.planar_and_faithful R tri sphere K
    s.left s.right s.across).1
  exact ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
        QuotientDartGeometry.dual_precubic _ _ _⟩,s.first.descent⟩

include sphere in
theorem decode (s : Split H K) (k : Dart (G := H) K → Color)
    (proper : (carrier R tri K).GraphColoring k) :
    ∃ C : (H.map (Q K)).Coloring Color,
      (∀ d, C (Q K d.val.fst) = k d) ∧
      Side H Kᶜ (PhysicalKempeBoundary.palette ∘ C ∘ Q K)
        (PhysicalKempeBoundary.palette (C none)) := by
  have faithful := (SingleClusterCarrier.planar_and_faithful R tri sphere K
    s.left s.right s.across).2
  let C := QuotientDartColoring.coloring R tri (Q K)
    (SingleClusterCarrier.label_surjective R sphere K s.across)
    (fun a b same => (faithful a b).mpr same) k proper
  exact ⟨C,fun d => QuotientDartColoring.coloring_dart R tri _ _ _ k proper d,outside C⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Shores
