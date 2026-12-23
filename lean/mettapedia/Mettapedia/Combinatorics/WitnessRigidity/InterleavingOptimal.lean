import Mettapedia.Combinatorics.WitnessRigidity.InterleavingBasis

/-!
# A minimality theorem for any exact table of lattice comparisons
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {g : Tree X} {h : Tree Y} {k : Tree Z}
variable {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
variable {I J : Type*} {F : I → Tree X} {G : J → Tree Y}
open Concept
variable {L : Type*} [CompleteLattice L]
variable {P : I → J → Prop} {U : I → L} {V : J → L}

def lowerValue (U : I → L) (c : Concept I J P) := ⨆ i ∈ c.extent, U i

theorem recover (hp : ∀ i j, P i j ↔ U i ≤ V j) (c : Concept I J P) (i : I) :
    i ∈ c.extent ↔ U i ≤ lowerValue U c := by
  constructor
  · intro hi
    exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  intro hi
  rw [← c.lowerPolar_intent]
  change ∀ ⦃j : J⦄, j ∈ c.intent → P i j
  intro j hj
  apply (hp i j).mpr
  exact hi.trans (iSup_le (fun a => iSup_le (fun ha =>
    (hp a j).mp (rel_extent_intent ha hj))))

def minimal (hp : ∀ i j, P i j ↔ U i ≤ V j) : Concept I J P ↪o L where
  toFun := lowerValue U
  inj' := by
    intro c d h
    apply Concept.ext
    ext i
    rw [recover hp,recover hp,h]
  map_rel_iff' := by
    intro c d
    change lowerValue U c ≤ lowerValue U d ↔ c ≤ d
    rw [← extent_subset_extent_iff]
    exact ⟨fun h i hi => (recover hp _ _).mpr (((recover hp _ _).mp hi).trans h),
      fun h => iSup_le fun i => iSup_le fun hi => (recover hp _ _).mp (h hi)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
