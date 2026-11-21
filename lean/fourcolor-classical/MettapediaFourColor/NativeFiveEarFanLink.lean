import MettapediaFourColor.NativeFiveEarFanGeometry
import MettapediaFourColor.NativeSimpleRealization
import MettapediaFourColor.EvenWheelBoundaryReading

/-!
# Ten consecutive five-valent vertices in the actual retained cyclic link

The eleven neighbours come from the native cyclic rotation and the
endpoint-faithful simple realization. Ten distinct supplied five-valent
neighbours leave at most one exception. Starting immediately after that
exception supplies a consecutive ten-vertex fan, with no choice of an
exterior colouring. This is recognition; compatible fan repair is separate.
-/
namespace FourColor.NativeFiveEarFanLink

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeFiveEarFanGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (five : (threes R core).card = 5)
  (F : NativeEarBatch.Form R (threes R core))

include geometry remote remaining odd five in
theorem supplied : ∃ rotation : SimpleGraphDartRotation.Data (rotationPrimalGraph F.map),
    ∃ d : (rotationPrimalGraph F.map).Dart,
      SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) rotation ∧
      d.fst = marker R core F ∧ (rotationPrimalGraph F.map).degree d.fst = 11 ∧
      ∃ start : Fin 11, ∀ j : Fin 10,
        degree F.map (PuncturedStarReturns.rim rotation d (n := 6)
          (start + ⟨j.val + 1,by omega⟩)) = 5 := by
  let faithful := NativeFiveEarFanGeometry.simple R core remaining F
  let G := rotationPrimalGraph F.map
  let rotation := NativeSimpleRealization.data F.map faithful
  let sphere := NativeSimpleRealization.sphere F.map faithful F.geometry
  obtain ⟨a,atCore⟩ := EulerianSphere.vertex_surjective F.map F.geometry (marker R core F)
  let d : G.Dart := NativeSimpleRealization.dartEquiv F.map faithful a
  have source : d.fst = marker R core F := atCore
  have arity : G.degree d.fst = 11 := by
    rw [source,NativeSimpleRealization.degree F.map faithful]
    exact NativeFiveEarFanGeometry.core_degree R core geometry remote remaining odd five F
  let rim : Fin 11 → F.Vertex := PuncturedStarReturns.rim rotation d (n := 6)
  let good : Finset (Fin 11) := Finset.univ.filter (fun i => degree F.map (rim i) = 5)
  obtain ⟨petals,count,profile⟩ := ten_neighbours R core geometry remote remaining five F
  have covered : petals ⊆ good.image rim := by
    intro v member
    obtain ⟨edge,atFive⟩ := profile v member
    have near : G.Adj d.fst v := by simpa only [source] using edge
    obtain ⟨i,value⟩ := WheelNeighborhood.covers rotation d sphere.cyclic arity near
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by
        change degree F.map (WheelNeighborhood.neighbor rotation d i) = 5
        rw [value]
        exact atFive⟩,value⟩
  have ten : 10 ≤ good.card := by
    have bound := (Finset.card_le_card covered).trans Finset.card_image_le
    rwa [count] at bound
  let bad := Finset.univ \ good
  have one : bad.card ≤ 1 := by
    have account := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    change bad.card + good.card = 11 at account
    omega
  have off (start : Fin 11) (chosen : ∀ i ∈ bad, i = start) (j : Fin 10) :
      degree F.map (rim (start + ⟨j.val + 1,by omega⟩)) = 5 := by
    have different : start + (⟨j.val + 1,by omega⟩ : Fin 11) ≠ start := by
      intro same
      have zero : (⟨j.val + 1,by omega⟩ : Fin 11) = 0 :=
        add_left_cancel (show start + (⟨j.val + 1,by omega⟩ : Fin 11) = start + 0 by
          simpa only [add_zero] using same)
      have value := congrArg Fin.val zero
      change j.val + 1 = 0 at value
      omega
    by_contra notFive
    have member : start + (⟨j.val + 1,by omega⟩ : Fin 11) ∈ bad := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_univ _,by simpa only [good,Finset.mem_filter,
        Finset.mem_univ,true_and] using notFive⟩
    exact different (chosen _ member)
  refine ⟨rotation,d,sphere,source,arity,?_⟩
  by_cases empty : bad = ∅
  · exact ⟨0,off 0 (by intro i member; simp only [empty,Finset.notMem_empty] at member)⟩
  · obtain ⟨start,member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    exact ⟨start,off start (fun i inside => Finset.card_le_one.mp one i inside start member)⟩

end
end FourColor.NativeFiveEarFanLink
