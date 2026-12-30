import Mettapedia.Combinatorics.WitnessRigidity.PairGroundControl

/-!
# A missing replacement certifies failure of all ordering events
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

def replace (A : Finset I) (x y : I) := insert y (A.erase x)

def holes (G : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) (x : I) :=
  (C A).filter fun y => replace A x y ∉ G

def defect (G : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) :=
  ∑ x ∈ A, (holes G C A x).card

def misses (G : Finset (Finset I)) (C : Finset I → Finset I) :=
  ∑ A ∈ G, defect G C A

def priority (x y z : I) := if z = x then 2 else if z = y then 1 else 0

def Mark (n : ℕ) (G : Finset (Finset I)) (C : Finset I → Finset I)
    (A : Finset I) (x y : I) (w : I → ℕ) :=
  Early n (insert y A) w ∧ Sorted (priority x y) w (insert y A) ∧
    clear n (insert y A) ((C A).erase y) G w

theorem mem_holes : y ∈ holes G C A x ↔ y ∈ C A ∧ replace A x y ∉ G := mem_filter

theorem replace_size (hx : x ∈ A) (hy : y ∉ A) : (replace A x y).card = A.card := by
  rw [replace,card_insert_of_notMem (by simp [hy]),card_erase_of_mem hx]
  have := card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
  omega

theorem Mark.unique (h : Mark n G C A x y w) (hz : z ∈ C A) (he : w z < n) :
    z = y := by
  by_contra hn
  exact he.not_ge (h.2.2.1 _ (mem_erase.mpr ⟨hn,hz⟩))

theorem Mark.swap (h : Mark n G C A x y w) (hh : Rows G C t D) (ha : A ∈ G)
    (hx : x ∈ A) (hy : y ∈ C A) (hb : B ∈ G) (hp : before B (C B) w) :
    B = replace A x y := by
  have hn : y ∉ A := disjoint_right.mp (hh.disj _ ha) hy
  have hxy : y ≠ x := fun he => hn (he.symm ▸ hx)
  have hl : w y < w x := h.2.1 _ (mem_insert_self ..) _ (mem_insert_of_mem hx)
    (by simp [priority,hxy])
  have hne : A ≠ B := by rintro rfl; exact hl.not_ge (hp _ hx _ hy).le
  obtain ⟨i,hi,hi'⟩ := hh.meets _ ha _ hb hne
  have he : Early n B w := fun z hz => (hp _ hz _ hi').trans (h.1 _ (mem_insert_of_mem hi))
  have hs := h.2.2.2 B hb he
  have hxb : x ∉ B := by
    intro hx'
    have hm := hp _ hx' _ hi'
    have hn : i ≠ x := by rintro rfl; exact lt_irrefl _ hm
    have hu := h.2.1 i (mem_insert_of_mem hi) x (mem_insert_of_mem hx)
      (by simp [priority,hn]; split <;> decide)
    exact hm.not_ge hu.le
  apply eq_of_subset_of_card_le _ (by rw [replace_size hx hn,hh.size _ ha,hh.size _ hb])
  intro z hz
  rcases mem_insert.mp (hs hz) with hzy|hz'
  · exact mem_insert.mpr (Or.inl hzy)
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hxb (he ▸ hz),hz'⟩)

theorem Mark.none (h : Mark n G C A x y w) (hh : Rows G C t D) (ha : A ∈ G)
    (hx : x ∈ A) (hy : y ∈ holes G C A x) (hb : B ∈ G) : ¬ before B (C B) w := by
  obtain ⟨hy,hn⟩ := mem_holes.mp hy
  exact fun hp => hn (h.swap hh ha hx hy hb hp ▸ hb)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
