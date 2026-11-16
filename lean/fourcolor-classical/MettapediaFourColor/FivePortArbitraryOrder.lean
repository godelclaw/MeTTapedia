import MettapediaFourColor.FivePortSideSupport

/-!
# Arbitrary physical port orders preserve joint support cardinality

A type is the unordered pair of singleton positions in a five-port
word. Every permutation of actual ports induces a genuine permutation
of these ten types. One global palette change transports each complete
field; no independent choice of boundary values is introduced.
-/
namespace FourColor.FivePortArbitraryOrder

open Mettapedia.GraphTheory.FourColor
open GoertzelV24RotationCutDartDecomposition TubeSlab
open Compositional.BoundaryKempeSwitch
open FivePortJointSupport (Kind pair rawWord)
open FivePortLayerWitness (NativeColour PaletteChange)
set_option backward.isDefEq.respectTransparency false

def pairSet (kind : Kind) : Finset (Fin 5) := {(pair kind).1,(pair kind).2}

def fromPair (a b : Fin 5) : Kind :=
  ⟨([3,5,9,17,6,10,18,12,20,24].idxOf (2^a.val+2^b.val)) % 10,
    Nat.mod_lt _ (by decide)⟩

theorem pair_different : ∀ kind : Kind, (pair kind).1 ≠ (pair kind).2 := by decide +kernel

theorem pair_code : ∀ a b : Fin 5, a ≠ b → pairSet (fromPair a b) = {a,b} := by
  decide +kernel

theorem pair_injective : Function.Injective pairSet := by decide +kernel

def action (permutation : Equiv.Perm (Fin 5)) (kind : Kind) : Kind :=
  fromPair (permutation (pair kind).1) (permutation (pair kind).2)

theorem action_set (permutation : Equiv.Perm (Fin 5)) (kind : Kind) :
    pairSet (action permutation kind) = (pairSet kind).map permutation.toEmbedding := by
  rw [action,pair_code _ _ (permutation.injective.ne (pair_different kind))]
  simp [pairSet]

theorem action_injective (permutation : Equiv.Perm (Fin 5)) :
    Function.Injective (action permutation) := by
  intro a b same
  apply pair_injective
  apply Finset.map_injective permutation.toEmbedding
  rw [← action_set,← action_set,same]

def typeEmbedding (permutation : Equiv.Perm (Fin 5)) : Kind ↪ Kind :=
  ⟨action permutation,action_injective permutation⟩

private theorem normalize : ∀ a b : Fin 5, a ≠ b →
    ∃ permutation : PaletteChange, ∀ i : Fin 5,
      rawWord (fromPair a b) i = PhysicalKempeBoundary.perm permutation
        (if i = a then blue else if i = b then purple else red) := by decide +kernel

theorem transport (permutation : Equiv.Perm (Fin 5)) (kind : Kind) :
    ∃ palette : PaletteChange, ∀ i,
      rawWord (action permutation kind) (permutation i) =
        PhysicalKempeBoundary.perm palette (rawWord kind i) := by
  obtain ⟨palette,normal⟩ := normalize (permutation (pair kind).1)
    (permutation (pair kind).2) (permutation.injective.ne (pair_different kind))
  refine ⟨palette,?_⟩
  intro i
  have actual := normal (permutation i)
  change rawWord (action permutation kind) (permutation i) =
    PhysicalKempeBoundary.perm palette
      (if permutation i = permutation (pair kind).1 then blue
        else if permutation i = permutation (pair kind).2 then purple else red) at actual
  have word : (if permutation i = permutation (pair kind).1 then blue
      else if permutation i = permutation (pair kind).2 then purple else red) = rawWord kind i := by
    by_cases first : i = (pair kind).1
    · simp [rawWord,first]
    · by_cases second : i = (pair kind).2
      · simp [rawWord,first,second,permutation.injective.eq_iff]
      · simp [rawWord,first,second,permutation.injective.eq_iff]
  rw [word] at actual
  exact actual

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop)

theorem supported (first second : Fin 5 ≃ BoundaryDart RS keep) (kind : Kind)
    (member : kind ∈ FivePortSideSupport.kinds RS keep first) :
    action (first.trans second.symm) kind ∈ FivePortSideSupport.kinds RS keep second := by
  obtain ⟨complete,observed⟩ := (FivePortSideSupport.mem_kinds RS keep first kind).mp member
  obtain ⟨palette,transported⟩ := transport (first.trans second.symm) kind
  apply (FivePortSideSupport.mem_kinds RS keep second _).mpr
  refine ⟨FivePortSideSupport.mapField RS keep (PhysicalKempeBoundary.perm palette)
    (PhysicalKempeBoundary.perm_zero palette) complete,?_⟩
  intro i
  have value := observed (first.symm (second i))
  have normalized := transported (first.symm (second i))
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] at value normalized
  change PhysicalKempeBoundary.perm palette (complete.color (second i).val) = _
  rw [value]
  exact normalized.symm

theorem cardinality (first second : Fin 5 ≃ BoundaryDart RS keep) :
    (FivePortSideSupport.kinds RS keep first).card ≤
      (FivePortSideSupport.kinds RS keep second).card := by
  have subset : (FivePortSideSupport.kinds RS keep first).map
      (typeEmbedding (first.trans second.symm)) ⊆ FivePortSideSupport.kinds RS keep second := by
    intro kind member
    obtain ⟨previous,onFirst,rfl⟩ := Finset.mem_map.mp member
    exact supported RS keep first second previous onFirst
  simpa only [Finset.card_map] using Finset.card_le_card subset

theorem cardinality_eq (first second : Fin 5 ≃ BoundaryDart RS keep) :
    (FivePortSideSupport.kinds RS keep first).card =
      (FivePortSideSupport.kinds RS keep second).card :=
  Nat.le_antisymm (cardinality RS keep first second) (cardinality RS keep second first)

end
end FourColor.FivePortArbitraryOrder
