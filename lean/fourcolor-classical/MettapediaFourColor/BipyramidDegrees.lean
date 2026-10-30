import MettapediaFourColor.BipyramidSphere
import MettapediaFourColor.SimpleSphericalBacking
import MettapediaFourColor.EulerianColouring

/-!
# Exact degrees and the unbounded Eulerian bipyramid family

Every rim vertex has degree four. The two poles have the rim length as
their degree. Thus every even cycle supplies a native Eulerian sphere;
odd cycles supply precisely two odd-degree vertices for the extension test.
-/

namespace FourColor.BipyramidDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

def poleEmbedding (k : Fin 6) : I ↪ Dart I where
  toFun i := (k,i)
  inj' := fun _ _ eq => congrArg Prod.snd eq

theorem north_darts :
    (system c root noFixed).dartsAt (.inr false) =
      Finset.univ.map (poleEmbedding (I := I) 0) := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inr false) = _
  ext d
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [RotationSystem.dartsAt,system,raw,source,poleEmbedding,Function.Embedding.coeFn_mk,Prod.mk.injEq,Fin.ext_iff]

theorem south_darts :
    (system c root noFixed).dartsAt (.inr true) =
      Finset.univ.map (poleEmbedding (I := I) 2) := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inr true) = _
  ext d
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [RotationSystem.dartsAt,system,raw,source,poleEmbedding,Function.Embedding.coeFn_mk,Prod.mk.injEq,Fin.ext_iff]

theorem rim_darts (i : I) :
    (system c root noFixed).dartsAt (.inl i) =
      {(1,i),(3,i),(4,i),(5,c.symm i)} := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inl i) = _
  ext d
  rcases d with ⟨k,j⟩
  fin_cases k <;> simp [RotationSystem.dartsAt,system,raw,source,Prod.mk.injEq,Fin.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

theorem degree_north : EulerianSphere.degree (system c root noFixed) (.inr false) =
    Fintype.card I := by
  rw [EulerianSphere.degree,north_darts,Finset.card_map,Finset.card_univ]

theorem degree_south : EulerianSphere.degree (system c root noFixed) (.inr true) =
    Fintype.card I := by
  rw [EulerianSphere.degree,south_darts,Finset.card_map,Finset.card_univ]

theorem degree_rim (i : I) : EulerianSphere.degree (system c root noFixed) (.inl i) = 4 := by
  rw [EulerianSphere.degree,rim_darts]
  change ({(1,i),(3,i),(4,i),(5,c.symm i)} : Finset (Dart I)).card = 4
  simp [Prod.mk.injEq,Fin.ext_iff]

theorem even_degrees (even : Even (Fintype.card I)) :
    EulerianSphere.EvenDegrees (system c root noFixed) := by
  rintro (i | pole)
  · rw [degree_rim]
    decide
  · cases pole
    · rwa [degree_north]
    · rwa [degree_south]

theorem simple (noTwo : ∀ i, c (c i) ≠ i) :
    Function.Injective (system c root noFixed).endpoints :=
  SimpleSphericalBacking.endpoint_injective _ (source_pair_injective c noFixed noTwo)

theorem simple_sphere (rim : ∀ i j, c.SameCycle i j) (noTwo : ∀ i, c (c i) ≠ i) :
    SphericalSixStarSupply.Sphere (rotationPrimalGraph (system c root noFixed))
      (graphData (system c root noFixed) (simple c root noFixed noTwo)) :=
  SimpleSphericalBacking.sphere _ (geometry c root noFixed rim) (simple c root noFixed noTwo)

theorem three_colourable (rim : ∀ i j, c.SameCycle i j) (even : Even (Fintype.card I)) :
    (rotationPrimalGraph (system c root noFixed)).Colorable 3 :=
  EulerianColouring.three_colourable _ (geometry c root noFixed rim)
    (even_degrees c root noFixed even)

end
end FourColor.BipyramidDarts
