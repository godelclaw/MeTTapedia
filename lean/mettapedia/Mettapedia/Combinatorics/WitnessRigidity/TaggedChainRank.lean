import Mettapedia.Combinatorics.WitnessRigidity.TaggedChainLevels

/-!
# All matrices with this support have full column rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
open Finset Priced TaggedWitness
open scoped Classical

variable {I P : Type*} {k d : ℕ}

open SpokeFit
variable [Fintype I]

theorem full (I : Type*) [Fintype I] (k : ℕ) :
    best ℕ (hit (I := I) (k := k)) univ = Fintype.card I * (k+1) := by
  rw [pins.best_eq]
  have eq (i : I) : best ℕ (localHit (k := k) i) univ = k+1 := by
    refine le_antisymm ?_ (best_iff.mpr ⟨cost,(local_eq i).ge⟩)
    obtain ⟨p,hp⟩ := achieved ℕ (localHit (k := k) i) univ
    exact hp.symm.trans_le (cap p i)
  change ∑ i : I, best ℕ (localHit (k := k) i) univ = _
  simp [eq]

theorem rank {K : Type*} [Field K] {M : Matrix (Row I k) (Test I k) K}
    (fit : Fits hit M) : M.rank = Fintype.card I * (k+1) := by
  have up : M.rank ≤ Fintype.card I * (k+1) := by
    simpa only [Test,Fintype.card_prod,Fintype.card_fin] using M.rank_le_card_width
  obtain ⟨p,hp⟩ := achieved ℕ (hit (I := I) (k := k)) univ
  rw [full] at hp
  exact le_antisymm up (hp.symm.trans_le (ordered_bound fit p))

end Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
