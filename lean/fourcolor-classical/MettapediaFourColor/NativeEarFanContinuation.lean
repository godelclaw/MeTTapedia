import MettapediaFourColor.NativeTightEarBatch
import MettapediaFourColor.FanHoleBatchWitness

/-!
# Mixed fan fillings after joint native ear deletion

Both sizes of fan contribute to one parity equation on the actual
retained vertices. An even spherical output is coloured independently.
That one complete field reconstructs the fan centres and then all ears.
-/

namespace FourColor.NativeEarFanContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open NativeThreeFringeSupply EulerianSphere FanHoleSite FanHoleBatch

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (F : NativeEarBatch.Form R (threes R core))

def Supplied : Prop := ∃ n : ℕ, 0 < n ∧ ∃ sites : Fin n → Site F.map,
  Independent F.map sites ∧ Cancel sites

theorem reduction (step : Supplied R core F) :
    ∃ (n : ℕ) (sites : Fin n → Site F.map) (out : ParityOutput F.map sites),
      Nat.card out.rotation.D < Nat.card R.D ∧
      ∃ (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3))
        (full : (rotationPrimalGraph R).Coloring (Fin 4)),
        ∀ v : out.Vertex,
          full (F.vertexMap (out.retained v).val) = (C v).castSucc := by
  obtain ⟨n,positive,sites,independent,cancel⟩ := step
  obtain ⟨out⟩ := parity_output_exists F.map sites F.geometry independent
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry
    (out.eulerian F.map sites cancel).even
  obtain ⟨whole,preserves⟩ := F.reconstruct (out.reconstruct F.map sites independent C)
  have size := out.darts
  have earSize := F.dart_count
  rw [Fintype.card_fin] at size
  refine ⟨n,sites,out,?_,C,whole,?_⟩
  · simp only [Nat.card_eq_fintype_card]
    omega
  · intro v
    rw [preserves,(out.reconstruct_kept F.map sites independent C (out.retained v))]
    simp only [Equiv.symm_apply_apply]

theorem colourable (step : Supplied R core F) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨_,_,_,_,_,whole,_⟩ := reduction R core F step
  exact ⟨whole⟩

end
end FourColor.NativeEarFanContinuation
