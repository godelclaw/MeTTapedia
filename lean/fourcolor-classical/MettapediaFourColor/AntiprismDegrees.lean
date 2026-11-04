import MettapediaFourColor.AntiprismSphere
import MettapediaFourColor.SimpleSphericalBacking

/-!
# Minimum-degree-five capped antiprisms

The exact native degrees and absence of parallel edges follow from the
twelve dart types. A rim of length at least five therefore lies beyond
the degree-two/four supply mechanism.
-/

namespace FourColor.AntiprismDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

def poleEmbedding (k : Fin 12) : I ↪ Dart I where
  toFun i := (k,i)
  inj' := fun _ _ eq => congrArg Prod.snd eq

theorem north_darts :
    (system c root noFixed).dartsAt (.inr false) =
      Finset.univ.map (poleEmbedding (I := I) 0) := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inr false) = _
  ext d
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [source,poleEmbedding,Function.Embedding.coeFn_mk,
    Prod.mk.injEq,Fin.ext_iff]

theorem south_darts :
    (system c root noFixed).dartsAt (.inr true) =
      Finset.univ.map (poleEmbedding (I := I) 2) := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inr true) = _
  ext d
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [source,poleEmbedding,Function.Embedding.coeFn_mk,
    Prod.mk.injEq,Fin.ext_iff]

theorem top_darts (i : I) :
    (system c root noFixed).dartsAt (.inl (false,i)) =
      {(1,i),(4,i),(5,c.symm i),(8,i),(10,c.symm i)} := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inl (false,i)) = _
  ext d
  rcases d with ⟨k,j⟩
  fin_cases k <;> simp [source,Prod.mk.injEq,Fin.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

theorem bottom_darts (i : I) :
    (system c root noFixed).dartsAt (.inl (true,i)) =
      {(3,i),(6,i),(7,c.symm i),(9,i),(11,i)} := by
  change (Finset.univ.filter fun d : Dart I => source c d = .inl (true,i)) = _
  ext d
  rcases d with ⟨k,j⟩
  fin_cases k <;> simp [source,Prod.mk.injEq,Fin.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

theorem degree_north : EulerianSphere.degree (system c root noFixed) (.inr false) =
    Fintype.card I := by
  rw [EulerianSphere.degree,north_darts,Finset.card_map,Finset.card_univ]

theorem degree_south : EulerianSphere.degree (system c root noFixed) (.inr true) =
    Fintype.card I := by
  rw [EulerianSphere.degree,south_darts,Finset.card_map,Finset.card_univ]

theorem degree_top (i : I) : EulerianSphere.degree (system c root noFixed) (.inl (false,i)) = 5 := by
  rw [EulerianSphere.degree,top_darts]
  change ({(1,i),(4,i),(5,c.symm i),(8,i),(10,c.symm i)} : Finset (Dart I)).card = 5
  simp [Prod.mk.injEq,Fin.ext_iff]

theorem degree_bottom (i : I) : EulerianSphere.degree (system c root noFixed) (.inl (true,i)) = 5 := by
  rw [EulerianSphere.degree,bottom_darts]
  change ({(3,i),(6,i),(7,c.symm i),(9,i),(11,i)} : Finset (Dart I)).card = 5
  simp [Prod.mk.injEq,Fin.ext_iff]

theorem minimum_five (length : 5 ≤ Fintype.card I) (v : Vertex I) :
    5 ≤ EulerianSphere.degree (system c root noFixed) v := by
  rcases v with ⟨side,i⟩ | pole
  · cases side <;> simp [degree_top,degree_bottom]
  · cases pole <;> simpa [degree_north,degree_south] using length

theorem simple (noTwo : ∀ i, c (c i) ≠ i) :
    Function.Injective (system c root noFixed).endpoints :=
  SimpleSphericalBacking.endpoint_injective _ (source_pair_injective c noFixed noTwo)

theorem simple_sphere (rim : ∀ i j, c.SameCycle i j) (noTwo : ∀ i, c (c i) ≠ i) :
    SphericalSixStarSupply.Sphere (rotationPrimalGraph (system c root noFixed))
      (graphData (system c root noFixed) (simple c root noFixed noTwo)) :=
  SimpleSphericalBacking.sphere _ (geometry c root noFixed rim) (simple c root noFixed noTwo)

end
end FourColor.AntiprismDarts
