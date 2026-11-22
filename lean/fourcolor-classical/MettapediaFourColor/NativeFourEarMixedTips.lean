import MettapediaFourColor.NativeFourEarTips

/-!
# Two six-valent neighbours are exactly the unmatched four-ear tips

Every actual lifted ear connector has degree five. At four ears precisely
two core neighbours remain outside these disjoint pairs. Thus two distinct
six-valent neighbours exhaust the unmatched tips; every other rim vertex
is an actual five-valent connector. Colouring is not used.
-/
namespace FourColor.NativeFourEarMixedTips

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
  (old : degree R core = 2 * (threes R core).card + 6)
  (four : (threes R core).card = 4)
  (a b : F.Vertex) (different : a ≠ b)
  (nearA : (rotationPrimalGraph F.map).Adj (marker R core F) a)
  (nearB : (rotationPrimalGraph F.map).Adj (marker R core F) b)
  (sixA : degree F.map a = 6) (sixB : degree F.map b = 6)

include geometry remote remaining old four different nearA nearB sixA sixB in
theorem tips_eq : NativeFourEarTips.tips R core geometry remaining F = {a,b} := by
  have member (v : F.Vertex)
      (near : (rotationPrimalGraph F.map).Adj (marker R core F) v)
      (six : degree F.map v = 6) :
      v ∈ NativeFourEarTips.tips R core geometry remaining F := by
    apply Finset.mem_sdiff.mpr
    refine ⟨((rotationPrimalGraph F.map).mem_neighborFinset _ _).mpr near,?_⟩
    intro active
    have five := (NativeFourEarTips.active_profile R core geometry remote remaining F v active).2
    omega
  have subset : ({a,b} : Finset F.Vertex) ⊆
      NativeFourEarTips.tips R core geometry remaining F := by
    intro v inside
    simp only [Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with rfl | rfl
    · exact member _ nearA sixA
    · exact member _ nearB sixB
  have count := NativeFourEarTips.budget R core geometry remote remaining F old
  rw [four] at count
  have two : (NativeFourEarTips.tips R core geometry remaining F).card = 2 := by omega
  exact (Finset.eq_of_subset_of_card_le subset (by rw [two,Finset.card_pair different])).symm

include geometry remote remaining old four different nearA nearB sixA sixB in
theorem other_five (v : F.Vertex)
    (near : (rotationPrimalGraph F.map).Adj (marker R core F) v)
    (notA : v ≠ a) (notB : v ≠ b) : degree F.map v = 5 := by
  have active : v ∈ NativeFourEarTips.active R core geometry remaining F := by
    by_contra absent
    have tip : v ∈ NativeFourEarTips.tips R core geometry remaining F :=
      Finset.mem_sdiff.mpr
        ⟨((rotationPrimalGraph F.map).mem_neighborFinset _ _).mpr near,absent⟩
    rw [tips_eq R core geometry remote remaining F old four a b different nearA nearB sixA sixB]
      at tip
    simp only [Finset.mem_insert,Finset.mem_singleton] at tip
    exact tip.elim notA notB
  exact (NativeFourEarTips.active_profile R core geometry remote remaining F v active).2

end
end FourColor.NativeFourEarMixedTips
