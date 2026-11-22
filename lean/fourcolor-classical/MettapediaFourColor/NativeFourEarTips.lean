import MettapediaFourColor.NativeFiveEarFanLink
import MettapediaFourColor.NativeEarTriangleContinuation

/-!
# Four actual ear pairs leave precisely two retained tips

Distinct lifted connector pairs account for twice the number of ears in
the actual child core link. Saturated degree accounting leaves six minus
the ear count unmatched vertices. At four ears these are two actual tips;
every other core neighbour is one of the supplied five-valent connectors.
No successful colouring or later fan reduction is assumed.
-/
namespace FourColor.NativeFourEarTips

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeFiveEarFanGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (F : NativeEarBatch.Form R (threes R core))

def active : Finset F.Vertex := Finset.univ.image (lifted R core geometry remaining F)

def tips : Finset F.Vertex :=
  (rotationPrimalGraph F.map).neighborFinset (marker R core F) \ active R core geometry remaining F

include geometry remote remaining in
theorem active_card : (active R core geometry remaining F).card = 2 * (threes R core).card := by
  rw [active,Finset.card_image_of_injective _ (lifted_injective R core geometry remaining F),
    Finset.card_univ]
  simp only [Connector,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    NativeTightEarPacking.marked_card R core geometry remote]
  omega

include geometry remote remaining in
theorem active_profile (v : F.Vertex) (member : v ∈ active R core geometry remaining F) :
    (rotationPrimalGraph F.map).Adj (marker R core F) v ∧ degree F.map v = 5 := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp member
  exact ⟨lifted_adjacent R core geometry remaining F x,
    lifted_five R core geometry remote remaining F x⟩

include geometry remote remaining in
theorem budget (old : degree R core = 2 * (threes R core).card + 6) :
    (tips R core geometry remaining F).card + (threes R core).card = 6 := by
  let G := rotationPrimalGraph F.map
  have subset : active R core geometry remaining F ⊆ G.neighborFinset (marker R core F) := by
    intro v member
    exact (G.mem_neighborFinset _ _).mpr
      (active_profile R core geometry remote remaining F v member).1
  have balance := Finset.card_sdiff_add_card_eq_card subset
  rw [SimpleGraph.card_neighborFinset_eq_degree] at balance
  have count := active_card R core geometry remote remaining F
  have faithful := NativeFiveEarFanGeometry.simple R core remaining F
  have compare : G.degree (marker R core F) = degree F.map (marker R core F) :=
    (G.degree_instance_independent _ _ _).trans
      (NativeSimpleRealization.degree F.map faithful _)
  have arity := NativeEarTriangleContinuation.core_degree R core remote F old
  change (tips R core geometry remaining F).card +
    (active R core geometry remaining F).card = G.degree (marker R core F) at balance
  rw [count,compare,arity] at balance
  omega

include geometry remote remaining in
theorem supplied (old : degree R core = 2 * (threes R core).card + 6)
    (four : (threes R core).card = 4) :
    ∃ a b : F.Vertex, a ≠ b ∧ tips R core geometry remaining F = {a,b} ∧
      degree F.map a ≤ 6 ∧ degree F.map b ≤ 6 ∧
      ∀ v, (rotationPrimalGraph F.map).Adj (marker R core F) v →
        v ≠ a → v ≠ b → degree F.map v = 5 := by
  have count := budget R core geometry remote remaining F old
  have two : (tips R core geometry remaining F).card = 2 := by omega
  obtain ⟨a,b,different,equal⟩ := Finset.card_eq_two.mp two
  have profile (v : F.Vertex) (member : v ∈ tips R core geometry remaining F) :
      degree F.map v ≤ 6 := by
    have near := ((rotationPrimalGraph F.map).mem_neighborFinset _ _).mp
      (Finset.mem_sdiff.mp member).1
    rcases NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
        remaining.isolated remaining.noShared F v near.ne.symm with five | six <;> omega
  refine ⟨a,b,different,equal,profile a (equal.symm ▸ (by simp)),
    profile b (equal.symm ▸ (by simp)),?_⟩
  intro v near notA notB
  have member : v ∈ active R core geometry remaining F := by
    by_contra absent
    have tip : v ∈ tips R core geometry remaining F :=
      Finset.mem_sdiff.mpr ⟨((rotationPrimalGraph F.map).mem_neighborFinset _ _).mpr near,absent⟩
    rw [equal] at tip
    simp only [Finset.mem_insert,Finset.mem_singleton] at tip
    exact tip.elim notA notB
  exact (active_profile R core geometry remote remaining F v member).2

end
end FourColor.NativeFourEarTips
