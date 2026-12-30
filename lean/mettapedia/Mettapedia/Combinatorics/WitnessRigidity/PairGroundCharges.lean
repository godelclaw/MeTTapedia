import Mettapedia.Combinatorics.WitnessRigidity.PairGroundSwap

/-!
# At most t plus one bad replacements can charge the same order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F F₀ : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}
variable {K : I → ((I → ℕ) → ℝ) → ℝ} {q w : I → ℕ}

def amount (n : ℕ) (G : Finset (Finset I)) (C : Finset I → Finset I)
    (A : Finset I) (w : I → ℕ) :=
  ∑ x ∈ A, ∑ y ∈ holes G C A x, bit (Mark n G C A x y w)

def active (n : ℕ) (G : Finset (Finset I)) (C : Finset I → Finset I) (w : I → ℕ) :=
  G.filter fun A => ∃ x ∈ A, ∃ y ∈ holes G C A x, Mark n G C A x y w

theorem Mark.last (h : Mark n G C A x y w) (hx : x ∈ A) (hz : z ∈ A) (hn : z ≠ x) :
    w z < w x :=
  h.2.1 _ (mem_insert_of_mem hz) _ (mem_insert_of_mem hx)
    (by simp [priority,hn]; split <;> decide)

theorem amount_zero (ha : A ∈ G) (hn : A ∉ active n G C w) : amount n G C A w = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  have h : ¬ Mark n G C A x y w :=
    fun h => hn (mem_filter.mpr ⟨ha,x,hx,y,hy,h⟩)
  simp [bit,h]

theorem amount_one (ha : A ∈ active n G C w) : amount n G C A w = 1 := by
  obtain ⟨_,x,hx,y,hy,hm⟩ := mem_filter.mp ha
  unfold amount
  rw [sum_eq_single_of_mem x hx]
  · rw [sum_eq_single_of_mem y hy]
    · simp [bit,hm]
    intro z hz hn
    have hh : ¬ Mark n G C A x z w :=
      fun h => hn (hm.unique (mem_holes.mp hz).1 (h.1 _ (mem_insert_self ..)))
    simp [bit,hh]
  intro z hz hn
  apply sum_eq_zero
  intro u _
  have hh : ¬ Mark n G C A z u w :=
    fun h => (hm.last hx hz hn).not_ge (h.last hz hx hn.symm).le
  simp [bit,hh]

theorem sum_amount (n : ℕ) (G : Finset (Finset I)) (C : Finset I → Finset I) (w : I → ℕ) :
    (∑ A ∈ G, amount n G C A w) = ((active n G C w).card:ℝ) := by
  rw [← sum_subset (show active n G C w ⊆ G from filter_subset _ _)
    (fun _ ha hn => amount_zero ha hn),sum_congr rfl fun _ ha => amount_one ha]
  simp

theorem active_bound (h : Rows G C t D) (n : ℕ) (w : I → ℕ) :
    (active n G C w).card ≤ t+1 := by
  rcases (active n G C w).eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  obtain ⟨ha,x,_,y,hy,hm⟩ := mem_filter.mp ha
  have hn : y ∉ A := disjoint_right.mp (h.disj _ ha) (mem_holes.mp hy).1
  have hs : active n G C w ⊆ (insert y A).powersetCard t := by
    intro B hb
    obtain ⟨hb,_,_,_,_,hh⟩ := mem_filter.mp hb
    exact mem_powersetCard.mpr ⟨hm.2.2.2 B hb (fun _ hi => hh.1 _ (mem_insert_of_mem hi)),
      h.size _ hb⟩
  refine (card_le_card hs).trans ?_
  rw [card_powersetCard,card_insert_of_notMem hn,h.size _ ha,Nat.choose_succ_self_right]

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
