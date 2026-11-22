import MettapediaFourColor.SixTipFanModel
import MettapediaFourColor.SixTipFanConnected
import MettapediaFourColor.ClosedElevenFanCarrier

/-!
# The actual six-tip fan has a strict planar quotient and complete repair

Whole-graph recognition transports the original rotation. Actual star
bypasses supply a connected complement. Every complete colouring of the
strict retained-dart quotient reconstructs the complete original graph
after at most one shared exterior exchange. Admission to a restricted
recursive colouring domain is a separate obligation.
-/
namespace FourColor.SixTipFanNative

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev P := SixTipFanRecognition.port rotation d cyclic arity tri five six sphere low
abbrev H := SixTipFanRecognition.graph (G := G) rotation d
abbrev Model := SixTipFanModel.Model rotation d cyclic arity tri five six sphere low
abbrev E := SixTipFanModel.iso rotation d cyclic arity tri five six sphere low
abbrev data := GraphRotationTransport.pull (E rotation d cyclic arity tri five six sphere low)
  rotation

theorem triangular : Triangular (data rotation d cyclic arity tri five six sphere low) :=
  GraphRotationTransport.triangular (E rotation d cyclic arity tri five six sphere low) rotation tri

theorem spherical : SphericalSixStarSupply.Sphere
    (Model rotation d cyclic arity tri five six sphere low)
    (data rotation d cyclic arity tri five six sphere low) :=
  GraphRotationTransport.sphere (E rotation d cyclic arity tri five six sphere low)
    rotation tri sphere

theorem outer_edges (i j : Fin 11) (distance : i.val + 1 = j.val) :
    (H (G := G) rotation d).Adj
      (P rotation d cyclic arity tri five six sphere low i.succ)
      (P rotation d cyclic arity tri five six sphere low j.succ) := by
  have away : i ≠ 10 := by
    intro same
    have value := congrArg Fin.val same
    have bound := j.isLt
    change i.val = 10 at value
    omega
  have index : j = i + 1 := Fin.ext (by
    simp only [Fin.val_add,Fin.val_one]
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega)
  change G.Adj (SingleSixRimStars.boundary rotation d cyclic arity tri i)
    (SingleSixRimStars.boundary rotation d cyclic arity tri j)
  rw [index]
  exact SingleSixOuterCircuit.ordinary_edge rotation d cyclic arity tri five six i away

theorem first_edge : (H (G := G) rotation d).Adj
    (P rotation d cyclic arity tri five six sphere low 0)
    (P rotation d cyclic arity tri five six sphere low 1) :=
  (SingleSixRimStars.last_corner rotation d cyclic arity tri five six 0).1

theorem last_edge : (H (G := G) rotation d).Adj
    (P rotation d cyclic arity tri five six sphere low 0)
    (P rotation d cyclic arity tri five six sphere low 11) :=
  (SingleSixRimStars.middle rotation d cyclic arity tri five six 10).1.symm

theorem middle : ClosedElevenFanConnected.MiddleFacial
    (P rotation d cyclic arity tri five six sphere low)
    (data rotation d cyclic arity tri five six sphere low) := by
  intro i
  apply GraphRotationTransport.corner (E rotation d cyclic arity tri five six sphere low) rotation
  change Corner rotation
    (P rotation d cyclic arity tri five six sphere low (hat (m := 5) i.succ.castSucc)).val
    (ClosedElevenFanModel.nativePetal rotation d (i.succ,false))
    (ClosedElevenFanModel.nativePetal rotation d (i.castSucc,true))
  rw [SixTipFanRecognition.hat_value]
  dsimp only [ClosedElevenFanModel.nativePetal]
  fin_cases i
  · exact SingleSixRimStars.middle rotation d cyclic arity tri five six 2
  · exact SingleSixRimStars.middle rotation d cyclic arity tri five six 4
  · exact SingleSixRimStars.middle rotation d cyclic arity tri five six 6
  · exact SingleSixRimStars.middle rotation d cyclic arity tri five six 8

include degrees in
theorem connected : ((Model rotation d cyclic arity tri five six sphere low).induce
    (ClosedPairedFanQuotient.cluster (m := 5)
      (P rotation d cyclic arity tri five six sphere low))ᶜ).Connected :=
  SixTipFanConnected.connected (P rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.injective rotation d cyclic arity tri five six sphere low degrees)
    (SixTipFanRecognition.independent rotation d cyclic arity tri five six sphere low degrees)
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (spherical rotation d cyclic arity tri five six sphere low).cyclic
    (spherical rotation d cyclic arity tri five six sphere low).connected
    (middle rotation d cyclic arity tri five six sphere low)
    (outer_edges rotation d cyclic arity tri five six sphere low)
    (first_edge rotation d cyclic arity tri five six sphere low)
    (last_edge rotation d cyclic arity tri five six sphere low)

theorem rim_value (i : Fin 11) : (E rotation d cyclic arity tri five six sphere low)
    (ClosedElevenFanSeparation.rim (P rotation d cyclic arity tri five six sphere low) i) =
      PuncturedStarReturns.rim rotation d (n := 6) i := by
  fin_cases i <;> rfl

theorem turns (i j : Fin 11) (distance : i.val + 1 = j.val) :
    (data rotation d cyclic arity tri five six sphere low).toRotationSystem.phi
      ⟨(ClosedElevenFanSeparation.rim (P rotation d cyclic arity tri five six sphere low) i,
        .inr none),(ClosedElevenFanSeparation.hub_adjacent
          (P rotation d cyclic arity tri five six sphere low) i).symm⟩ =
      ⟨(.inr none,ClosedElevenFanSeparation.rim
        (P rotation d cyclic arity tri five six sphere low) j),
        ClosedElevenFanSeparation.hub_adjacent
          (P rotation d cyclic arity tri five six sphere low) j⟩ := by
  have index : j = i + 1 := Fin.ext (by
    simp only [Fin.val_add,Fin.val_one]
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega)
  have corner : Corner (data rotation d cyclic arity tri five six sphere low) (.inr none)
      (ClosedElevenFanSeparation.rim (P rotation d cyclic arity tri five six sphere low) i)
      (ClosedElevenFanSeparation.rim (P rotation d cyclic arity tri five six sphere low) j) := by
    apply GraphRotationTransport.corner (E rotation d cyclic arity tri five six sphere low) rotation
    rw [rim_value,rim_value,index]
    exact EvenWheelBoundaryReading.hub_corner rotation d cyclic arity i
  exact corner.2.2

abbrev Dart := ClosedElevenFanCarrier.Dart (H := H (G := G) rotation d)
  (P rotation d cyclic arity tri five six sphere low)
abbrev carrier := ClosedElevenFanCarrier.carrier
  (P rotation d cyclic arity tri five six sphere low)
  (data rotation d cyclic arity tri five six sphere low)
  (triangular rotation d cyclic arity tri five six sphere low)

include degrees in
theorem smaller_geometry : (carrier rotation d cyclic arity tri five six sphere low).Planar ∧
    Nat.card (Dart rotation d cyclic arity tri five six sphere low) < Nat.card G.Dart := by
  have result := ClosedElevenFanCarrier.smaller_geometry
    (P rotation d cyclic arity tri five six sphere low)
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (spherical rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.injective rotation d cyclic arity tri five six sphere low degrees)
    (connected rotation d cyclic arity tri five six sphere low degrees)
  have count := Nat.card_congr
    (GraphRotationTransport.darts (E rotation d cyclic arity tri five six sphere low))
  exact ⟨result.1,result.2.trans_eq count⟩

include degrees in
theorem reconstruct (field : Dart rotation d cyclic arity tri five six sphere low → Color)
    (proper : (carrier rotation d cyclic arity tri five six sphere low).GraphColoring field) :
    ∃ C : (ClosedPairedFanQuotient.source (m := 5) (H := H (G := G) rotation d)
      (P rotation d cyclic arity tri five six sphere low)).Coloring Color,
    ∃ D : (H (G := G) rotation d).Coloring Color,
    ∃ h : History (ClosedPairedFanQuotient.exteriorColor (m := 5)
      (P rotation d cyclic arity tri five six sphere low)
      (SixTipFanRecognition.independent rotation d cyclic arity tri five six sphere low degrees)
      C) D,
      h.length ≤ 1 ∧
      (∀ e : Dart rotation d cyclic arity tri five six sphere low,
        C (ClosedPairedFanQuotient.quotient (m := 5)
          (P rotation d cyclic arity tri five six sphere low) e.val.fst) = field e) ∧
      ∃ full : G.Coloring Color, ∀ v : ClosedElevenFanRecognition.Exterior rotation d,
        full v.val = D v := by
  obtain ⟨C,D,h,length,readback,F,kept⟩ := ClosedElevenFanCarrier.reconstruct
    (P rotation d cyclic arity tri five six sphere low)
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (spherical rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.injective rotation d cyclic arity tri five six sphere low degrees)
    (connected rotation d cyclic arity tri five six sphere low degrees)
    (SixTipFanRecognition.independent rotation d cyclic arity tri five six sphere low degrees)
    (GraphRotationTransport.planar_of_sphere _
      (triangular rotation d cyclic arity tri five six sphere low)
      (spherical rotation d cyclic arity tri five six sphere low))
    (turns rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.extraVertex rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.extra_edge rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.tip_star rotation d cyclic arity tri five six sphere low) field proper
  let iso := E rotation d cyclic arity tri five six sphere low
  let full : G.Coloring Color := .mk (fun v => F (iso.symm v))
    (fun edge => F.valid (iso.symm.map_rel_iff.mpr edge))
  refine ⟨C,D,h,length,readback,full,?_⟩
  intro v
  change F (iso.symm (iso (.inl v))) = D v
  rw [iso.symm_apply_apply]
  exact kept v

end
end FourColor.SixTipFanNative
