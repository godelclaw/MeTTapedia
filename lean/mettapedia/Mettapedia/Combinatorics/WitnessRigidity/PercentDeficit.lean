import Mettapedia.Combinatorics.WitnessRigidity.PercentLive

/-!
# Losing few edges to degree defects
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipSparse
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {x y z : Bits I}
variable {i j : I} {S T U : Finset I} {m : Bits I → ℝ}

variable {k : ℕ} {u v : I} {side : I → Bool}

def deficient (G : I → I → Prop) := univ.filter (fun i => (nb G i).card ≠ 100)

def outer (G : I → I → Prop) := univ.filter (fun i => ¬ Full G i)

def both (G : I → I → Prop) := (arcs G).filter (fun p => Full G p.1 ∧ Full G p.2)

def Rich (G : I → I → Prop) :=
  1000000000 * Fintype.card I ≤ 10000000 * (arcs G).card + Fintype.card I

theorem deficit (hd : ∀ i, (nb G i).card ≤ 100) :
    (deficient G).card + (arcs G).card ≤ 100 * Fintype.card I := by
  have he (i) : (if (nb G i).card ≠ 100 then 1 else 0) + (nb G i).card ≤ 100 := by
    have := hd i
    split <;> omega
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,← sum_filter] at hh
  rw [number_arcs]
  simpa [deficient,mul_comm] using hh

theorem outer_limit (hg : Sparse G k) : (outer G).card ≤ 100 * (deficient G).card := by
  apply le_trans _ ((targets_le _ _ univ).trans (SkipSparse.cap hg.degree (deficient G) univ))
  apply card_le_card
  intro i hi
  have hh := (mem_filter.mp hi).2
  unfold Full at hh
  push Not at hh
  obtain ⟨j,hj,he⟩ := hh
  exact mem_targets.mpr ⟨mem_univ _,j,mem_filter.mpr ⟨mem_univ _,he⟩,hg.sym _ _ (mem_nb.mp hj)⟩

theorem both_limit (hg : Sparse G k) :
    (arcs G).card ≤ (both G).card + 20000 * (deficient G).card := by
  let A := between G (outer G) univ
  let B := between G univ (outer G)
  have he : arcs G ⊆ both G ∪ (A ∪ B) := by
    intro p hp
    by_cases h₁ : Full G p.1
    · by_cases h₂ : Full G p.2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h₁,h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_between.mpr
          ⟨mem_arcs.mp hp,mem_univ _,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_between.mpr
        ⟨mem_arcs.mp hp,mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_univ _⟩))
  have ha : A.card ≤ 100 * (outer G).card := SkipSparse.cap hg.degree _ _
  have hb : B.card = A.card := SkipSparse.reverse hg.sym _ _
  have hc := (card_le_card he).trans (card_union_le _ _)
  have ht := card_union_le A B
  have hh := outer_limit hg
  omega

theorem many (hg : Sparse G k) (hr : Rich G) :
    9999 * Fintype.card I ≤ 100 * (both G).card := by
  have he := deficit hg.degree
  have hh := both_limit hg
  unfold Rich at hr
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
