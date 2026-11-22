import MettapediaFourColor.ClosedElevenFanModel
import MettapediaFourColor.ClosedElevenFanConnected
import MettapediaFourColor.ClosedFanRetainedHatCarrier

/-!
# Geometry supplies the actual retained-hat eleven-fan reduction

An all-five rim around an eleven-valent vertex supplies the whole model,
its actual spherical rotation and a connected complement. The literal
carrier is faithfully planar and has strictly fewer actual source darts.
Every complete colouring of that carrier reconstructs the complete source,
retaining one whole final exterior after at most one physical exchange.
Recursive admission of the smaller carrier is a separate obligation.
-/
namespace FourColor.ClosedElevenFanNative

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
  (five : ∀ i : Fin 11, G.degree (PuncturedStarReturns.rim rotation d (n := 6) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev P := ClosedElevenFanRecognition.port rotation d cyclic arity tri five sphere low
abbrev H := ClosedElevenFanRecognition.graph (G := G) rotation d
abbrev Model := ClosedElevenFanModel.Model rotation d cyclic arity tri five sphere low
abbrev E := ClosedElevenFanModel.iso rotation d cyclic arity tri five sphere low
abbrev data := GraphRotationTransport.pull (E rotation d cyclic arity tri five sphere low) rotation

theorem triangular : Triangular (data rotation d cyclic arity tri five sphere low) :=
  GraphRotationTransport.triangular (E rotation d cyclic arity tri five sphere low) rotation tri

theorem spherical : SphericalSixStarSupply.Sphere
    (Model rotation d cyclic arity tri five sphere low)
    (data rotation d cyclic arity tri five sphere low) :=
  GraphRotationTransport.sphere (E rotation d cyclic arity tri five sphere low) rotation tri sphere

theorem outer_edges (i : Fin 11) : (H (G := G) rotation d).Adj
    (P rotation d cyclic arity tri five sphere low i.succ)
    (P rotation d cyclic arity tri five sphere low (i + 1).succ) := by
  change G.Adj (FiveRimAnnulus.boundary rotation d cyclic arity tri i)
    (FiveRimAnnulus.boundary rotation d cyclic arity tri (i + 1))
  exact (FiveRimAnnulus.outer_first rotation d cyclic arity tri five i).1

theorem first_edge : (H (G := G) rotation d).Adj
    (P rotation d cyclic arity tri five sphere low 0)
    (P rotation d cyclic arity tri five sphere low 1) :=
  (FiveRimAnnulus.last_corner rotation d cyclic arity tri five 0).1

theorem middle : ClosedElevenFanConnected.MiddleFacial
    (P rotation d cyclic arity tri five sphere low)
    (data rotation d cyclic arity tri five sphere low) := by
  intro i
  apply GraphRotationTransport.corner (E rotation d cyclic arity tri five sphere low) rotation
  change Corner rotation
    (P rotation d cyclic arity tri five sphere low (hat (m := 5) i.succ.castSucc)).val
    (ClosedElevenFanModel.nativePetal rotation d (i.succ,false))
    (ClosedElevenFanModel.nativePetal rotation d (i.castSucc,true))
  rw [ClosedElevenFanRecognition.hat_value]
  dsimp only [ClosedElevenFanModel.nativePetal]
  fin_cases i
  · exact FiveRimAnnulus.outer_middle rotation d cyclic arity tri five 2
  · exact FiveRimAnnulus.outer_middle rotation d cyclic arity tri five 4
  · exact FiveRimAnnulus.outer_middle rotation d cyclic arity tri five 6
  · exact FiveRimAnnulus.outer_middle rotation d cyclic arity tri five 8

include degrees in
theorem connected : ((Model rotation d cyclic arity tri five sphere low).induce
    (ClosedFanRetainedHatQuotient.cluster (k := 4)
      (P rotation d cyclic arity tri five sphere low))ᶜ).Connected :=
  ClosedElevenFanConnected.connected (P rotation d cyclic arity tri five sphere low)
    (ClosedElevenFanRecognition.injective rotation d cyclic arity tri five sphere low degrees)
    (ClosedElevenFanRecognition.independent rotation d cyclic arity tri five sphere low degrees)
    (data rotation d cyclic arity tri five sphere low)
    (triangular rotation d cyclic arity tri five sphere low)
    (spherical rotation d cyclic arity tri five sphere low).cyclic
    (spherical rotation d cyclic arity tri five sphere low).connected
    (middle rotation d cyclic arity tri five sphere low)
    (outer_edges rotation d cyclic arity tri five sphere low)
    (first_edge rotation d cyclic arity tri five sphere low)
    (ClosedElevenFanRecognition.tip_edge rotation d cyclic arity tri five sphere low)

abbrev Dart := ClosedFanRetainedHatCarrier.Dart (k := 4)
  (H := H (G := G) rotation d) (P rotation d cyclic arity tri five sphere low)
abbrev carrier := ClosedFanRetainedHatCarrier.carrier (k := 4)
  (P rotation d cyclic arity tri five sphere low)
  (data rotation d cyclic arity tri five sphere low)
  (triangular rotation d cyclic arity tri five sphere low)

include degrees in
theorem smaller_geometry : (carrier rotation d cyclic arity tri five sphere low).Planar ∧
    Nat.card (Dart rotation d cyclic arity tri five sphere low) < Nat.card G.Dart := by
  have result := ClosedFanRetainedHatCarrier.smaller_geometry (k := 4)
    (P rotation d cyclic arity tri five sphere low)
    (data rotation d cyclic arity tri five sphere low)
    (triangular rotation d cyclic arity tri five sphere low)
    (spherical rotation d cyclic arity tri five sphere low)
    (ClosedElevenFanRecognition.injective rotation d cyclic arity tri five sphere low degrees)
    (connected rotation d cyclic arity tri five sphere low degrees)
  have count := Nat.card_congr
    (GraphRotationTransport.darts (E rotation d cyclic arity tri five sphere low))
  exact ⟨result.1,result.2.trans_eq count⟩

include degrees in
theorem reconstruct (field : Dart rotation d cyclic arity tri five sphere low → Color)
    (proper : (carrier rotation d cyclic arity tri five sphere low).GraphColoring field) :
    ∃ C : (ClosedFanRetainedHatQuotient.source (k := 4) (H := H (G := G) rotation d)
      (P rotation d cyclic arity tri five sphere low)).Coloring Color,
    ∃ D : (H (G := G) rotation d).Coloring Color,
    ∃ h : History (ClosedFanRetainedHatQuotient.exteriorColor (k := 4)
      (P rotation d cyclic arity tri five sphere low)
      (ClosedElevenFanRecognition.independent rotation d cyclic arity tri five sphere low degrees)
      C) D,
      h.length ≤ 1 ∧
      (∀ e : Dart rotation d cyclic arity tri five sphere low,
        C (ClosedFanRetainedHatQuotient.quotient (k := 4)
          (P rotation d cyclic arity tri five sphere low) e.val.fst) = field e) ∧
      ∃ full : G.Coloring Color, ∀ v : ClosedElevenFanRecognition.Exterior rotation d,
        full v.val = D v := by
  obtain ⟨C,D,h,length,readback,F,kept⟩ := ClosedFanRetainedHatCarrier.reconstruct (k := 4)
    (P rotation d cyclic arity tri five sphere low)
    (data rotation d cyclic arity tri five sphere low)
    (triangular rotation d cyclic arity tri five sphere low)
    (spherical rotation d cyclic arity tri five sphere low)
    (ClosedElevenFanRecognition.injective rotation d cyclic arity tri five sphere low degrees)
    (connected rotation d cyclic arity tri five sphere low degrees)
    (ClosedElevenFanRecognition.independent rotation d cyclic arity tri five sphere low degrees)
    (ClosedElevenFanRecognition.tip_edge rotation d cyclic arity tri five sphere low)
    (ClosedElevenFanRecognition.last_edge rotation d cyclic arity tri five sphere low degrees)
    (ClosedElevenFanRecognition.tip_star rotation d cyclic arity tri five sphere low) field proper
  let iso := E rotation d cyclic arity tri five sphere low
  let full : G.Coloring Color := .mk (fun v => F (iso.symm v))
    (fun edge => F.valid (iso.symm.map_rel_iff.mpr edge))
  refine ⟨C,D,h,length,readback,full,?_⟩
  intro v
  change F (iso.symm (iso (.inl v))) = D v
  rw [iso.symm_apply_apply]
  exact kept v

end
end FourColor.ClosedElevenFanNative
