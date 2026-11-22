import MettapediaFourColor.OddFiveModel
import MettapediaFourColor.RetainedHatUniformConnected
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# Geometrically supplied retained-hat quotients at every odd width

Complete source stars and the retained outer closing edge supply a whole
paired fan. Actual star bypasses prove connectedness of the complete
complement. Its planar strict quotient reconstructs the entire source
through one actual singleton exterior exchange. Recursive admission is
proved separately from this constructive geometry and witness law.
-/
namespace FourColor.OddFiveNative

open Color SimpleGraph Equiv Equiv.Perm PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5),
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev P := OddFivePorts.port rotation d cyclic arity tri five sphere minimum
abbrev H := OddSingleSixPorts.graph (G := G) rotation d (m := m)
abbrev Model := OddFiveModel.Model rotation d cyclic arity tri five sphere minimum
abbrev E := OddFiveModel.iso rotation d cyclic arity tri five sphere minimum
abbrev data := GraphRotationTransport.pull (E rotation d cyclic arity tri five sphere minimum)
  rotation

theorem triangular : Triangular (data rotation d cyclic arity tri five sphere minimum) :=
  GraphRotationTransport.triangular (E rotation d cyclic arity tri five sphere minimum)
    rotation tri

theorem spherical : SphericalSixStarSupply.Sphere
    (Model rotation d cyclic arity tri five sphere minimum)
    (data rotation d cyclic arity tri five sphere minimum) :=
  GraphRotationTransport.sphere (E rotation d cyclic arity tri five sphere minimum)
    rotation tri sphere

theorem boundary_edges (i : Fin (2 * m + 5)) : (H (G := G) rotation d (m := m)).Adj
    (P rotation d cyclic arity tri five sphere minimum i.castSucc)
    (P rotation d cyclic arity tri five sphere minimum i.succ) := by
  cases i using Fin.cases with
  | zero => exact (FiveRimAnnulus.last_corner rotation d cyclic arity tri five 0).1
  | succ j =>
    let a : Fin (2 * m + 5) := ⟨j.val,by omega⟩
    have index : a + 1 = j.succ := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one,a,Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    have edge := (FiveRimAnnulus.outer_first rotation d cyclic arity tri five a).1
    rw [index] at edge
    exact edge

theorem middle : RetainedHatUniformConnected.MiddleFacial
    (P rotation d cyclic arity tri five sphere minimum)
    (data rotation d cyclic arity tri five sphere minimum) := by
  intro i left
  apply GraphRotationTransport.corner (E rotation d cyclic arity tri five sphere minimum)
    rotation
  change Corner rotation
    (P rotation d cyclic arity tri five sphere minimum (hat (m := m + 2) i.castSucc)).val
    (OddSingleSixRecognition.nativePetal rotation d (i,false))
    (OddSingleSixRecognition.nativePetal rotation d (⟨i.val - 1,by have := i.isLt; omega⟩,true))
  rw [OddFivePorts.hat_value]
  let j : Fin (2 * m + 5) := ⟨2 * i.val,by have := i.isLt; omega⟩
  have first : OddSingleSixIndices.slot (m := m) (i,false) = j + 1 := by
    apply Fin.ext
    simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false,
      Fin.val_add,Fin.val_one,j]
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have second : OddSingleSixIndices.slot (m := m)
      (⟨i.val - 1,by have := i.isLt; omega⟩,true) = j := by
    apply Fin.ext
    simp only [OddSingleSixIndices.slot,Fin.val_mk,ite_true,j]
    omega
  change Corner rotation (FiveRimAnnulus.boundary rotation d cyclic arity tri j)
    (PuncturedStarReturns.rim rotation d (OddSingleSixIndices.slot (i,false)))
    (PuncturedStarReturns.rim rotation d
      (OddSingleSixIndices.slot (⟨i.val - 1,by have := i.isLt; omega⟩,true)))
  rw [first,second]
  exact FiveRimAnnulus.outer_middle rotation d cyclic arity tri five j

include degrees in
theorem connected : ((Model rotation d cyclic arity tri five sphere minimum).induce
    (ClosedFanRetainedHatQuotient.cluster (k := m + 1)
      (P rotation d cyclic arity tri five sphere minimum))ᶜ).Connected :=
  RetainedHatUniformConnected.connected (P rotation d cyclic arity tri five sphere minimum)
    (OddFivePorts.injective rotation d cyclic arity tri five sphere minimum degrees)
    (OddFivePorts.independent rotation d cyclic arity tri
      five sphere minimum degrees)
    (data rotation d cyclic arity tri five sphere minimum)
    (triangular rotation d cyclic arity tri five sphere minimum)
    (spherical rotation d cyclic arity tri five sphere minimum).cyclic
    (spherical rotation d cyclic arity tri five sphere minimum).connected
    (middle rotation d cyclic arity tri five sphere minimum)
    (boundary_edges rotation d cyclic arity tri five sphere minimum)
    (OddFivePorts.tip_edge rotation d cyclic arity tri five sphere minimum)

abbrev K := ClosedFanRetainedHatQuotient.cluster (k := m + 1)
  (P rotation d cyclic arity tri five sphere minimum)
abbrev q := SingleClusterQuotient.quotient (K rotation d cyclic arity tri five sphere minimum)
abbrev Source := SingleClusterQuotient.source
  (K rotation d cyclic arity tri five sphere minimum)
  (Model rotation d cyclic arity tri five sphere minimum)
abbrev Dart := SingleClusterCarrier.Dart
  (G := Model rotation d cyclic arity tri five sphere minimum)
  (K rotation d cyclic arity tri five sphere minimum)
abbrev carrier := SingleClusterCarrier.carrier
  (data rotation d cyclic arity tri five sphere minimum)
  (triangular rotation d cyclic arity tri five sphere minimum)
  (K rotation d cyclic arity tri five sphere minimum)

include degrees in
theorem planar_and_faithful : (carrier rotation d cyclic arity tri five sphere minimum).Planar ∧
    ∀ a b : Dart rotation d cyclic arity tri five sphere minimum,
      (carrier rotation d cyclic arity tri five sphere minimum).CNode a b ↔
        q rotation d cyclic arity tri five sphere minimum a.val.fst =
          q rotation d cyclic arity tri five sphere minimum b.val.fst :=
  SingleClusterCarrier.planar_and_faithful
    (data rotation d cyclic arity tri five sphere minimum)
    (triangular rotation d cyclic arity tri five sphere minimum)
    (spherical rotation d cyclic arity tri five sphere minimum)
    (K rotation d cyclic arity tri five sphere minimum)
    (ClosedFanRetainedHatQuotient.cluster_connected (k := m + 1)
      (P rotation d cyclic arity tri five sphere minimum))
    (connected rotation d cyclic arity tri five sphere minimum degrees)
    (ClosedFanRetainedHatQuotient.crosses (k := m + 1)
      (P rotation d cyclic arity tri five sphere minimum)
      (OddFivePorts.injective rotation d cyclic arity tri five sphere minimum degrees))

theorem strict_darts : Nat.card (Dart rotation d cyclic arity tri five sphere minimum) <
    Nat.card G.Dart :=
  (ClosedFanRetainedHatQuotient.strict_darts (k := m + 1)
    (P rotation d cyclic arity tri five sphere minimum)).trans_eq
    (Nat.card_congr (GraphRotationTransport.darts
      (E rotation d cyclic arity tri five sphere minimum)))

include degrees in
theorem colourable_of_source
    (C : (Source rotation d cyclic arity tri five sphere minimum).Coloring Color) :
    G.Colorable 4 := by
  obtain ⟨D,_,_,full,_⟩ := ClosedFanRetainedHatQuotient.reconstruct (k := m + 1)
    (P rotation d cyclic arity tri five sphere minimum)
    (OddFivePorts.independent rotation d cyclic arity tri five sphere minimum degrees)
    (OddFivePorts.injective rotation d cyclic arity tri five sphere minimum degrees)
    (OddFivePorts.tip_edge rotation d cyclic arity tri five sphere minimum)
    (OddFivePorts.last_edge rotation d cyclic arity tri five sphere minimum)
    (OddFivePorts.tip_star rotation d cyclic arity tri five sphere minimum) C
  let iso := E rotation d cyclic arity tri five sphere minimum
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let original : G.Coloring Color := .mk (fun v => full (iso.symm v))
    (fun edge => full.valid (iso.symm.map_rel_iff.mpr edge))
  exact ⟨G.recolorOfEmbedding palette.toEmbedding original⟩

end
end FourColor.OddFiveNative
