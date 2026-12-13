import MettapediaFourColor.NativeFewEarFrontier
import MettapediaFourColor.TriangleFrontReconstruction

/-!
# Shared triangle propagation after actual joint ear deletion

The smaller sphere retains all edges between surviving vertices. A
second strict descent restricts its primal graph to the three-colour
problem. All retained labels are read back on the same original darts.
-/
namespace FourColor.NativeEarTriangleFront

open SimpleGraph Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open NativeThreeFringeSupply TriangleFront

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (F : NativeEarBatch.Form R (threes R core))

local notation "G" => rotationPrimalGraph F.map

theorem reduction (simple : NativeSimpleCore.Simple F.map)
    (step : ¬ Stalled (G)) :
    ∃ (S : Finset F.Vertex) (C : (Outside (G) S).Coloring (Fin 3))
        (full : (rotationPrimalGraph R).Coloring (Fin 4)),
      Nat.card (Outside (G) S).Dart < Nat.card R.D ∧
      (∀ v : ↥(↑S : Set F.Vertex)ᶜ, full (F.vertexMap v.val) = (C v).castSucc) ∧
      (∀ v ∈ S, full (F.vertexMap v) = 3) := by
  obtain ⟨S,_,_,strict,C,child,kept,restored,_⟩ := TriangleFront.reduction step
  obtain ⟨full,values⟩ := F.reconstruct child
  have equate : Nat.card (G).Dart = Nat.card F.map.D :=
    Nat.card_congr (NativeSimpleRealization.dartEquiv F.map simple).symm
  have size : Nat.card F.map.D ≤ Nat.card R.D := by
    have count := F.dart_count
    simp only [Nat.card_eq_fintype_card]
    omega
  exact ⟨S,C,full,strict.trans_le (equate.le.trans size),
    fun v => (values v.val).trans (kept v),fun v h => (values v).trans (restored v h)⟩

theorem colourable (simple : NativeSimpleCore.Simple F.map) (step : ¬ Stalled (G)) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨_,_,full,_⟩ := reduction R core F simple step
  exact ⟨full⟩

end FourColor.NativeEarTriangleFront
