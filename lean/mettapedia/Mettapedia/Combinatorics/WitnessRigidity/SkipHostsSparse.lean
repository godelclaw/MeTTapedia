import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsSizes

/-!
# Avoiding all small dense subsets simultaneously
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}

def crowded (V : Type*) [Fintype V] (k : ℕ) :=
  (range (10101*k)).biUnion fun i => badSize V (i+1)

theorem sparse_count (V : Type*) [Fintype V] (hp : 0 < Fintype.card V)
    (hs : dilation*(10101*k) ≤ Fintype.card V) :
    7 * (crowded V k).card ≤ Fintype.card (Wiring V) := by
  refine (Nat.mul_le_mul_left 7 card_biUnion_le).trans ?_
  apply geometric
  intro i hi
  exact bad_size V hp ((Nat.mul_le_mul_left dilation hi).trans hs)

theorem sparse (hh : σ ∉ crowded V k) : Sparse (adj σ) k := by
  refine ⟨symmetry σ,degree σ,?_⟩
  intro T ht
  have he := internal_edges σ T
  have hu : (internal σ T).card < cutoff T.card := by
    by_cases hz : T.card = 0
    · have h₀ : T = ∅ := card_eq_zero.mp hz
      simp [h₀,internal,slots,cutoff,excess]
    by_contra! h
    apply hh
    refine mem_biUnion.mpr ⟨T.card-1,mem_range.mpr (by omega),?_⟩
    rw [show T.card - 1 + 1 = T.card by omega]
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,h⟩⟩
  unfold cutoff excess at hu
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
