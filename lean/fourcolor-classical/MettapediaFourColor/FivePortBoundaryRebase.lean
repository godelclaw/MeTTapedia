import MettapediaFourColor.FivePortLayerWitness

/-!
# Cyclic boundary changes preserve the joint five-port invariant

Rotate or reverse the five actual coordinates. Singleton pairs move by a
genuine permutation of the ten types; the five adjacent-pair types remain
the cap base. A single global palette change transports complete supported
words. This supplies the two independent coordinate changes needed when a
native ten-cycle layer is put in a geometric normal form.
-/
namespace FourColor.FivePortBoundaryRebase

open Mettapedia.GraphTheory.FourColor
open Compositional.BoundaryKempeSwitch
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open FivePortJointSupport (Kind pair rawWord canonical types)
open FivePortLayerReflection (Good decode)
open FivePortLayerWitness (PaletteChange)

def coordinate (shift : Fin 5) (reverse : Bool) (i : Fin 5) : Fin 5 :=
  if reverse then shift-i else shift+i

def inverseShift (shift : Fin 5) (reverse : Bool) : Fin 5 :=
  if reverse then shift else -shift

theorem coordinate_inverse : ∀ shift reverse i,
    coordinate (inverseShift shift reverse) reverse (coordinate shift reverse i) = i ∧
      coordinate shift reverse (coordinate (inverseShift shift reverse) reverse i) = i := by
  decide +kernel

def coordinates (shift : Fin 5) (reverse : Bool) : Fin 5 ≃ Fin 5 where
  toFun := coordinate shift reverse
  invFun := coordinate (inverseShift shift reverse) reverse
  left_inv := fun i => (coordinate_inverse shift reverse i).1
  right_inv := fun i => (coordinate_inverse shift reverse i).2

def action (shift : Fin 5) (reverse : Bool) (kind : Kind) : Kind :=
  let first := coordinate shift reverse (pair kind).1
  let second := coordinate shift reverse (pair kind).2
  let code := 2^first.val + 2^second.val
  ⟨([3,5,9,17,6,10,18,12,20,24].idxOf code) % 10,Nat.mod_lt _ (by decide)⟩

theorem action_inverse : ∀ shift reverse kind,
    action (inverseShift shift reverse) reverse (action shift reverse kind) = kind ∧
      action shift reverse (action (inverseShift shift reverse) reverse kind) = kind := by
  decide +kernel

def typeEquiv (shift : Fin 5) (reverse : Bool) : Kind ≃ Kind where
  toFun := action shift reverse
  invFun := action (inverseShift shift reverse) reverse
  left_inv := fun kind => (action_inverse shift reverse kind).1
  right_inv := fun kind => (action_inverse shift reverse kind).2

theorem preserves_base : ∀ shift reverse kind,
    action shift reverse kind ∈ decode FivePortLayerCode.base ↔
      kind ∈ decode FivePortLayerCode.base := by decide +kernel

theorem canonical_transport : ∀ shift reverse kind,
    ∃ permutation : PaletteChange, ∀ i,
      rawWord (action shift reverse kind) (coordinate shift reverse i) =
        PhysicalKempeBoundary.perm permutation (rawWord kind i) := by decide +kernel

theorem good_image (shift : Fin 5) (reverse : Bool) (support : Finset Kind)
    (good : Good support) : Good (support.map (typeEquiv shift reverse).toEmbedding) := by
  rcases good with containsBase | many
  · left
    intro kind member
    let previous := (typeEquiv shift reverse).symm kind
    have same : action shift reverse previous = kind :=
      (typeEquiv shift reverse).apply_symm_apply kind
    have previousBase : previous ∈ decode FivePortLayerCode.base :=
      (preserves_base shift reverse previous).mp (same ▸ member)
    exact Finset.mem_map.mpr ⟨previous,containsBase previousBase,same⟩
  · right
    simpa only [Finset.card_map] using many

universe u
variable {V I P : Type u}

theorem supported_rebase (shift : Fin 5) (reverse : Bool)
    (order : Fin 5 ≃ P) (tangle : PortTangle V I P) (kind : Kind)
    (supported : canonical kind ∈ supportInCoordinates order tangle) :
    canonical (action shift reverse kind) ∈ supportInCoordinates
      ((coordinates shift reverse).symm.trans order) tangle := by
  obtain ⟨permutation,transport⟩ := canonical_transport shift reverse kind
  have changed := FivePortJointSupport.supported_palette order tangle (canonical kind)
    (fun i => canonical (action shift reverse kind) (coordinate shift reverse i))
    (PhysicalKempeBoundary.perm permutation) (PhysicalKempeBoundary.perm_zero permutation)
    transport supported
  change (fun port => canonical (action shift reverse kind)
    (coordinate shift reverse (order.symm port))) ∈
      GoertzelV24PortTangleCutParity.taitSupport tangle at changed
  exact changed

theorem good_rebase (shift : Fin 5) (reverse : Bool)
    (order : Fin 5 ≃ P) (tangle : PortTangle V I P)
    (good : Good (types (supportInCoordinates order tangle))) :
    Good (types (supportInCoordinates
      ((coordinates shift reverse).symm.trans order) tangle)) := by
  apply FivePortLayerReflection.good_mono _ (good_image shift reverse _ good)
  intro kind member
  obtain ⟨previous,onSource,rfl⟩ := Finset.mem_map.mp member
  exact (FivePortJointSupport.mem_types _ _).mpr (supported_rebase shift reverse order tangle
    previous ((FivePortJointSupport.mem_types _ _).mp onSource))

end FourColor.FivePortBoundaryRebase
