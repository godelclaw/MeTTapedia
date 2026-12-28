import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesBlocks

/-!
# One block costs one address per subset of the remaining coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {d H : Finset V} {q r : ℕ}

omit [Fintype V] in
theorem in_tail {a : Finset V} (ha : a ⊆ d) (he : ¬ (a ∩ H).Nonempty) : a ⊆ d \ H := by
  intro x hx
  exact mem_sdiff.mpr ⟨ha hx,fun h => he ⟨x,mem_inter.mpr ⟨hx,h⟩⟩⟩

omit [Fintype V] in
theorem recover_set {a b : Finset V} (ha : a ⊆ d)
    (hh : a ∩ H ⊆ b) (he : a ∩ (d \ H) ⊆ b ∩ (d \ H)) : a ⊆ b := by
  intro x hx
  by_cases h : x ∈ H
  · exact hh (mem_inter.mpr ⟨hx,h⟩)
  exact (mem_inter.mp (he (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨ha hx,h⟩⟩))).1

omit [Fintype V] [Fintype W] in
theorem combine (j : V → W) (hj : Set.InjOn j ↑H) {c : Code V W}
    (hc : Good c (d \ H) r) (hq : 2^(d \ H).card + r ≤ q) :
    ∃ b : Code V W, Good b d q := by
  let k := d \ H
  obtain ⟨e,he,hinj⟩ := encoder k
  let b : Code V W := {
    mark := fun a => if (a ∩ H).Nonempty then paint H j a else c.mark a
    address := fun a => if (a ∩ H).Nonempty then e (a ∩ k) else 2^k.card + c.address a }
  change 2^k.card + r ≤ q at hq
  have he' (a) := he (a ∩ k) inter_subset_right
  refine ⟨b,?_,?_⟩
  · intro a ha hn
    dsimp [b]
    split
    · have := he' a
      omega
    next h =>
      have := hc.small a (in_tail ha h) hn
      omega
  intro a a' z ha ha' hn hn' hz hz' hab hm
  dsimp [b] at hab hm
  by_cases h : (a ∩ H).Nonempty <;> by_cases h' : (a' ∩ H).Nonempty <;>
    simp only [h,h',ite_true,ite_false] at hab hm
  · have ee : a ∩ k = a' ∩ k := hinj
      (mem_powerset.mpr inter_subset_right) (mem_powerset.mpr inter_subset_right) hab
    exact Subset.antisymm
      (recover_set ha (recover_block hj h' hz' hm.subset) ee.subset)
      (recover_set ha' (recover_block hj h hz hm.symm.subset) ee.symm.subset)
  · have := he' a
    omega
  · have := he' a'
    omega
  exact hc.recover _ _ _ (in_tail ha h) (in_tail ha' h') hn hn' hz hz'
    (Nat.add_left_cancel hab) hm

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
