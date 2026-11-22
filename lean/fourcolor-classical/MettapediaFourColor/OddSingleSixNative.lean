import MettapediaFourColor.OddSingleSixModel
import MettapediaFourColor.ClosedFanUniformConnected
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# An actual strict planar quotient and joint odd-fan reconstruction

The complete original exterior and all petal incidences are recognized
uniformly. Actual cyclic star bypasses supply a connected complement.
Every complete quotient colouring reconstructs the whole original graph
after at most one actual shared exterior component exchange. Native
recursive admission is a further resource-accounting obligation.
-/
namespace FourColor.OddSingleSixNative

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
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev P := OddSingleSixRecognition.ports rotation d cyclic arity tri five six sphere minimum
abbrev H := OddSingleSixPorts.graph (G := G) rotation d (m := m)
abbrev Model := OddSingleSixModel.Model rotation d cyclic arity tri five six sphere minimum
abbrev E := OddSingleSixModel.iso rotation d cyclic arity tri five six sphere minimum
abbrev data := GraphRotationTransport.pull (E rotation d cyclic arity tri five six sphere minimum)
  rotation

theorem triangular : Triangular (data rotation d cyclic arity tri five six sphere minimum) :=
  GraphRotationTransport.triangular (E rotation d cyclic arity tri five six sphere minimum)
    rotation tri

theorem spherical : SphericalSixStarSupply.Sphere
    (Model rotation d cyclic arity tri five six sphere minimum)
    (data rotation d cyclic arity tri five six sphere minimum) :=
  GraphRotationTransport.sphere (E rotation d cyclic arity tri five six sphere minimum)
    rotation tri sphere

theorem boundary_edges (i : Fin (2 * m + 5)) : (H (G := G) rotation d (m := m)).Adj
    (P rotation d cyclic arity tri five six sphere minimum i.castSucc)
    (P rotation d cyclic arity tri five six sphere minimum i.succ) := by
  cases i using Fin.cases with
  | zero => exact (SingleSixRimStars.last_corner rotation d cyclic arity tri five six 0).1
  | succ j =>
    let a : Fin (2 * m + 5) := ⟨j.val,by omega⟩
    have away : a ≠ -1 := by
      intro same
      have value := congrArg Fin.val same
      simp only [a,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false] at value
      have := j.isLt
      omega
    have index : a + 1 = j.succ := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one,a,Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    have edge := SingleSixOuterCircuit.ordinary_edge rotation d cyclic arity tri five six a away
    rw [index] at edge
    exact edge

theorem middle : ClosedFanUniformConnected.MiddleFacial
    (P rotation d cyclic arity tri five six sphere minimum)
    (data rotation d cyclic arity tri five six sphere minimum) := by
  intro i left right
  apply GraphRotationTransport.corner (E rotation d cyclic arity tri five six sphere minimum)
    rotation
  change Corner rotation
    (P rotation d cyclic arity tri five six sphere minimum (hat (m := m + 2) i)).val
    (OddSingleSixRecognition.nativePetal rotation d (⟨i.val,right⟩,false))
    (OddSingleSixRecognition.nativePetal rotation d (⟨i.val - 1,by omega⟩,true))
  rw [OddSingleSixPorts.hat_value]
  let j : Fin (2 * m + 5) := ⟨2 * i.val,by have := i.isLt; omega⟩
  have first : OddSingleSixIndices.slot (m := m) (⟨i.val,right⟩,false) = j + 1 := by
    apply Fin.ext
    simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false,
      Fin.val_add,Fin.val_one,j]
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have second : OddSingleSixIndices.slot (m := m) (⟨i.val - 1,by omega⟩,true) = j := by
    apply Fin.ext
    simp only [OddSingleSixIndices.slot,Fin.val_mk,ite_true,j]
    omega
  change Corner rotation (SingleSixRimStars.boundary rotation d cyclic arity tri j)
    (SingleSixRimStars.A rotation d (OddSingleSixIndices.slot (⟨i.val,right⟩,false)))
    (SingleSixRimStars.A rotation d (OddSingleSixIndices.slot (⟨i.val - 1,by omega⟩,true)))
  rw [first,second]
  exact SingleSixRimStars.middle rotation d cyclic arity tri five six j

include degrees in
theorem connected : ((Model rotation d cyclic arity tri five six sphere minimum).induce
    (ClosedPairedFanQuotient.cluster (m := m + 2)
      (P rotation d cyclic arity tri five six sphere minimum))ᶜ).Connected :=
  ClosedFanUniformConnected.connected (P rotation d cyclic arity tri five six sphere minimum)
    (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere minimum degrees)
    (OddSingleSixRecognition.independent rotation d cyclic arity tri
      five six sphere minimum degrees)
    (data rotation d cyclic arity tri five six sphere minimum)
    (triangular rotation d cyclic arity tri five six sphere minimum)
    (spherical rotation d cyclic arity tri five six sphere minimum).cyclic
    (spherical rotation d cyclic arity tri five six sphere minimum).connected
    (middle rotation d cyclic arity tri five six sphere minimum)
    (boundary_edges rotation d cyclic arity tri five six sphere minimum)

abbrev K := ClosedPairedFanQuotient.cluster (m := m + 2)
  (P rotation d cyclic arity tri five six sphere minimum)
abbrev q := SingleClusterQuotient.quotient (K rotation d cyclic arity tri five six sphere minimum)
abbrev Source := SingleClusterQuotient.source
  (K rotation d cyclic arity tri five six sphere minimum)
  (Model rotation d cyclic arity tri five six sphere minimum)
abbrev Dart := SingleClusterCarrier.Dart
  (G := Model rotation d cyclic arity tri five six sphere minimum)
  (K rotation d cyclic arity tri five six sphere minimum)
abbrev carrier := SingleClusterCarrier.carrier
  (data rotation d cyclic arity tri five six sphere minimum)
  (triangular rotation d cyclic arity tri five six sphere minimum)
  (K rotation d cyclic arity tri five six sphere minimum)

include degrees in
theorem planar_and_faithful : (carrier rotation d cyclic arity tri five six sphere minimum).Planar ∧
    ∀ a b : Dart rotation d cyclic arity tri five six sphere minimum,
      (carrier rotation d cyclic arity tri five six sphere minimum).CNode a b ↔
        q rotation d cyclic arity tri five six sphere minimum a.val.fst =
          q rotation d cyclic arity tri five six sphere minimum b.val.fst :=
  SingleClusterCarrier.planar_and_faithful
    (data rotation d cyclic arity tri five six sphere minimum)
    (triangular rotation d cyclic arity tri five six sphere minimum)
    (spherical rotation d cyclic arity tri five six sphere minimum)
    (K rotation d cyclic arity tri five six sphere minimum)
    (ClosedPairedFanQuotient.cluster_connected (m := m + 2) (by omega)
      (P rotation d cyclic arity tri five six sphere minimum))
    (connected rotation d cyclic arity tri five six sphere minimum degrees)
    (ClosedPairedFanQuotient.crosses (m := m + 2)
      (P rotation d cyclic arity tri five six sphere minimum)
      (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere minimum degrees))

theorem strict_darts : Nat.card (Dart rotation d cyclic arity tri five six sphere minimum) <
    Nat.card G.Dart :=
  (ClosedPairedFanQuotient.strict_darts (m := m + 2) (by omega)
    (P rotation d cyclic arity tri five six sphere minimum)).trans_eq
    (Nat.card_congr (GraphRotationTransport.darts
      (E rotation d cyclic arity tri five six sphere minimum)))

include degrees in
theorem colourable_of_source
    (C : (Source rotation d cyclic arity tri five six sphere minimum).Coloring Color) :
    G.Colorable 4 := by
  obtain ⟨D,_,_,full,_⟩ := ClosedPairedFanQuotient.reconstruct (m := m + 2) (by omega)
    (P rotation d cyclic arity tri five six sphere minimum)
    (OddSingleSixRecognition.independent rotation d cyclic arity tri
      five six sphere minimum degrees)
    (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere minimum degrees)
    (OddSingleSixPorts.separation rotation d cyclic arity tri five six sphere minimum)
    (OddSingleSixPorts.extraVertex rotation d cyclic arity tri five six sphere minimum)
    (OddSingleSixRecognition.extra_edge rotation d cyclic arity tri five six sphere minimum)
    (OddSingleSixRecognition.tip_star rotation d cyclic arity tri five six sphere minimum) C
  let iso := E rotation d cyclic arity tri five six sphere minimum
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let original : G.Coloring Color := .mk (fun v => full (iso.symm v))
    (fun edge => full.valid (iso.symm.map_rel_iff.mpr edge))
  exact ⟨G.recolorOfEmbedding palette.toEmbedding original⟩

end
end FourColor.OddSingleSixNative
