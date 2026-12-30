import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesIntersecting

/-!
# The short sides of binary columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Circle

variable [Fintype J] {Z : I → Finset J}


def side (Z : I → Finset J) (i : I) :=
  if 2*(Z i).card ≤ Fintype.card J then Z i else (Z i)ᶜ

theorem side_size (Z : I → Finset J) (i : I) :
    (side Z i).card = min (Z i).card (Fintype.card J - (Z i).card) := by
  have hh := card_le_univ (Z i)
  unfold side
  split
  · omega
  rw [card_compl]
  omega

theorem side_mem {u : J} :
    u ∈ side Z i ↔ (u ∈ Z i ↔ 2*(Z i).card ≤ Fintype.card J) := by
  by_cases hh : 2*(Z i).card ≤ Fintype.card J <;> simp [side,hh]

def column (G : Finset (Finset I)) (i : I) : Finset (↥G) :=
  univ.filter fun r => i ∈ r.val

theorem column_mem {r : ↥G} : r ∈ column G i ↔ i ∈ r.val := by simp [column]

theorem ArrayCovers.bits (h : ArrayCovers G 2) (hn : i ≠ j) (p q : Prop) :
    ∃ r : ↥G, (r ∈ column G i ↔ p) ∧ (r ∈ column G j ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [column_mem,hp,hq,iff_true,iff_false]
  · obtain ⟨S,hs,hx,_⟩ := h {i,j} ∅ (by simp) (by simp [hn])
    exact ⟨⟨_,hs⟩,hx (by simp),hx (by simp)⟩
  · obtain ⟨S,hs,hx,hy⟩ := h {i} {j} (by simp [hn]) (by simp)
    exact ⟨⟨_,hs⟩,hx (by simp),disjoint_right.mp hy (by simp)⟩
  · obtain ⟨S,hs,hx,hy⟩ := h {j} {i} (by simp [hn.symm]) (by simp)
    exact ⟨⟨_,hs⟩,disjoint_right.mp hy (by simp),hx (by simp)⟩
  obtain ⟨S,hs,_,hy⟩ := h ∅ {i,j} (by simp) (by simp [hn])
  exact ⟨⟨_,hs⟩,disjoint_right.mp hy (by simp),disjoint_right.mp hy (by simp)⟩

theorem ArrayCovers.oriented (h : ArrayCovers G 2) (i : I) :
    (side (column G) i).Nonempty := by
  by_cases hk : 2*(column G i).card ≤ Fintype.card (↥G)
  · obtain ⟨S,hs,hx,_⟩ := h {i} ∅ (by simp) (by simp)
    refine ⟨⟨_,hs⟩,side_mem.mpr ?_⟩
    rw [iff_true_intro hk,iff_true]
    exact column_mem.mpr (hx (by simp))
  obtain ⟨S,hs,_,hy⟩ := h ∅ {i} (by simp) (by simp)
  refine ⟨⟨_,hs⟩,side_mem.mpr ?_⟩
  rw [iff_false_intro hk,iff_false]
  exact mt column_mem.mp (disjoint_right.mp hy (by simp))

theorem ArrayCovers.short (h : ArrayCovers G 2) : Short (side (column G)) := by
  constructor
  · intro i
    rw [side_size]
    omega
  · intro i j
    by_cases hn : i = j
    · obtain ⟨y,hy⟩ := h.oriented i
      exact ⟨y,hy,hn ▸ hy⟩
    obtain ⟨r,h₁,h₂⟩ := h.bits hn (2*(column G i).card ≤ Fintype.card (↥G))
      (2*(column G j).card ≤ Fintype.card (↥G))
    exact ⟨r,side_mem.mpr h₁,side_mem.mpr h₂⟩
  intro i j hs
  by_contra hn
  obtain ⟨r,h₁,h₂⟩ := h.bits hn (2*(column G i).card ≤ Fintype.card (↥G))
    (¬2*(column G j).card ≤ Fintype.card (↥G))
  have := side_mem.mp (hs (side_mem.mpr h₁))
  exact iff_not_self (this.symm.trans h₂)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
