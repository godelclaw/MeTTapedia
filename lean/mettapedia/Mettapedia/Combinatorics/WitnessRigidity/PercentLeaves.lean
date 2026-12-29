import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseLocal
import Mettapedia.Combinatorics.WitnessRigidity.PercentMarginal

/-!
# How many fresh neighbors remain around a pinned edge?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipSparse
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {x y z : Bits I}
variable {i j : I} {S T U : Finset I} {m : Bits I → ℝ}

variable {k : ℕ} {u v : I} {side : I → Bool}

theorem common_neighbors (hg : Sparse G k) (hk : 0 < k) (hl : ∀ i, ¬ G i i) (hn : i ≠ j) :
    (nb G i ∩ nb G j).card ≤ 2 := by
  let A := ({i,j} : Finset I)
  let T := nb G i ∩ nb G j
  have ha : A.card = 2 := by simp [A,hn]
  have ht : T.card ≤ 100 := (card_le_card inter_subset_left).trans (hg.degree i)
  have he : countTo G A T = 2 * T.card := by
    have h₁ : T.filter (G i) = T := filter_eq_self.mpr fun _ hv =>
      mem_nb.mp (mem_inter.mp hv).1
    have h₂ : T.filter (G j) = T := filter_eq_self.mpr fun _ hv =>
      mem_nb.mp (mem_inter.mp hv).2
    rw [from_vertex]
    simp [A,hn,h₁,h₂,two_mul]
  have hd : Disjoint A T := by
    apply disjoint_left.mpr
    intro w hw hv
    rcases (by simpa [A] using hw : w = i ∨ w = j) with rfl|rfl
    · exact hl _ (mem_nb.mp (mem_inter.mp hv).1)
    · exact hl _ (mem_nb.mp (mem_inter.mp hv).2)
  have hu := card_union_le A T
  have hb := hg.localBound (A ∪ T) (by omega)
  have hf := inside hg.sym hd
  change T.card ≤ 2
  omega

theorem leaf_common (hg : Sparse G k) (hk : 0 < k) (hs : Across G side)
    (hu : G i u) (hn : u ≠ j) :
    (nb G u ∩ (nb G i ∪ nb G j)).card ≤ 2 := by
  apply le_trans _ (common_neighbors hg hk (fun v hv => hs v v hv rfl) hn)
  apply card_le_card
  intro v hv
  obtain ⟨hl,hr⟩ := mem_inter.mp hv
  refine mem_inter.mpr ⟨hl,(mem_union.mp hr).resolve_left ?_⟩
  intro hi
  have h₁ := hs _ _ hu
  have h₂ := hs _ _ (mem_nb.mp hi)
  have h₃ := hs _ _ (mem_nb.mp hl)
  exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False by decide) _ _ _ h₁ h₂ h₃

theorem fresh_leaves (hg : Sparse G k) (hk : 0 < k) (hs : Across G side)
    (hu : u ∈ (nb G i ∪ nb G j) \ ({i,j} : Finset I))
    (hd : (nb G u).card = 100) (hU : U ⊆ nb G i ∪ nb G j) :
    98 ≤ (nb G u \ U).card := by
  have hn := (mem_sdiff.mp hu).2
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hh : (nb G u ∩ (nb G i ∪ nb G j)).card ≤ 2 := by
    rcases mem_union.mp (mem_sdiff.mp hu).1 with hi|hj
    · exact leaf_common hg hk hs (mem_nb.mp hi) hn.2
    · rw [union_comm]
      exact leaf_common hg hk hs (mem_nb.mp hj) hn.1
  have ht := card_le_card (inter_subset_inter (Subset.refl (nb G u)) hU)
  have he := card_sdiff_add_card_inter (nb G u) U
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
