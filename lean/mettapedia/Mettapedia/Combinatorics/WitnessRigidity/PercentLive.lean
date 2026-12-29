import Mettapedia.Combinatorics.WitnessRigidity.PercentLeaves

/-!
# A uniform lower bound for live edges with full-degree neighbors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipSparse
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {x y z : Bits I}
variable {i j : I} {S T U : Finset I} {m : Bits I → ℝ}

variable {k : ℕ} {u v : I} {side : I → Bool}

def Full (G : I → I → Prop) (i : I) := ∀ j ∈ nb G i, (nb G j).card = 100

theorem Law.live (h : Law G ∅ z 179 m) (hg : Sparse G k) (hk : 0 < k)
    (hs : Across G side) (he : G i j) (hi : Full G i) (hj : Full G j) :
    438 / 1000 ≤ bulk m (fun x => Live G x i ∧ Live G x j) := by
  let S := ({i,j} : Finset I)
  let W := nb G i ∪ nb G j
  let T := W \ S
  have hn : i ≠ j := by rintro rfl; exact h.loop _ he
  have hS : S ⊆ W := by
    intro v hv
    rcases (by simpa [S] using hv : v = i ∨ v = j) with rfl|rfl
    · exact mem_union_right _ (mem_nb.mpr (h.sym _ _ he))
    · exact mem_union_left _ (mem_nb.mpr he)
  have hc : S.card = 2 := by simp [S,hn]
  have hw : W.card ≤ 200 := (card_union_le _ _).trans
    (Nat.add_le_add (hg.degree i) (hg.degree j))
  have ht : T.card ≤ 198 := by
    unfold T
    rw [card_sdiff_of_subset hS]
    omega
  have hu : S ∪ T = W := union_sdiff_of_subset hS
  have hd : (179/180:ℝ)^2 ≤ bulk m (Dark S) := by
    have hh := h.floor ∅ S
    have h₀ : bulk m (Dark ∅) = 1 := by simp [bulk,Dark,keep,h.total]
    simpa [hc,h₀] using hh
  have hh := grow (m := m) (by norm_num : (0:ℝ) ≤ 9959/10000) S T sdiff_disjoint (by
    intro u hv U hU hne
    rw [hu] at hU
    have hf : (nb G u).card = 100 :=
      (mem_union.mp (mem_sdiff.mp hv).1).elim (hi u) (hj u)
    exact h.improved hg.degree hne (fresh_leaves hg hk hs hv hf hU))
  rw [hu] at hh
  simp_rw [live_iff_dark he h.sym]
  have hm := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9959 / 10000)
    (by norm_num) ht
  exact le_trans (by norm_num)
    ((mul_le_mul hm hd (by positivity) (by positivity)).trans hh)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
