import Mettapedia.Combinatorics.WitnessRigidity.TwoNecessary

/-!
# Sharpness of the two false positives

One equation can miss exactly the complementary pair of triples.
Two such equations with disjoint missed pairs suffice, alongside
the affine equations identifying the copies.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection



open Spin.Packed

def diagonal (x : Finset Site) :=
  ∀ i : Fin 5, bit F (true,i) x - bit F (false,i) x = 0

def firstHalf (x : Finset Site) := univ.filter (fun i : Fin 5 => (false,i) ∈ x)

theorem diagonal_point (k : ℕ) : diagonal (point k) :=
  fun i => by rw [point_bit,point_bit]; exact sub_self _

theorem diagonal_half {x : Finset Site} (h : diagonal x) :
    x = (univ : Finset Bool) ×ˢ firstHalf x := by
  apply ext_bit (K := F)
  rintro ⟨b,i⟩
  have he : bit F (b,i) x = bit F (false,i) x := by
    cases b
    · rfl
    exact sub_eq_zero.mp (h i)
  rw [he]
  simp [bit,firstHalf]

theorem diagonal_cases {x : Finset Site} (h : diagonal x) :
    table x ≠ 0 ∨ ∃ j, x = rejected j := by
  classical
  let D := univ.filter diagonal
  have sub : support ∪ univ.image rejected ⊆ D := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact diagonal_point _
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact diagonal_point _
  have bound : D.card ≤ 32 := by
    have le : D.card ≤ (univ : Finset (Finset (Fin 5))).card :=
      card_le_card_of_injOn firstHalf (fun _ _ => mem_univ _) (fun a ha b hb e =>
        (diagonal_half (mem_filter.mp ha).2).trans
          (by rw [e]; exact (diagonal_half (mem_filter.mp hb).2).symm))
    simpa [Fintype.card_finset] using le
  have dis : Disjoint support (univ.image rejected) := by
    rw [disjoint_left]
    intro y ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,e⟩ := mem_image.mp hb
    exact accepted_in i (e ▸ rejected_out j)
  have he := eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint dis,support,card_image_of_injective _ accepted_inj,
      card_image_of_injective _ rejected_inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    exact bound)
  have hx : x ∈ D := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [← he] at hx
  simpa [table,eq_comm] using hx

def slot (x : Finset Site) (i : ℕ) :=
  if hi : 0 < i ∧ i ≤ 5 then 1 + bit F (false,⟨i-1,by omega⟩) x else (1:F)

def slotNum (k i : ℕ) : F :=
  if 0 < i ∧ i ≤ 5 ∧ k.testBit (i-1) then -1 else 1

theorem slot_point (k : ℕ) : slot (point k) = slotNum k := by
  funext i
  by_cases hi : 0 < i ∧ i ≤ 5
  · rw [slot,dite_eq_left hi]
    simp [slotNum,hi,bit,mem_point]
    split <;> simp [Spin.twice]
  simp [slot,slotNum,hi]
  grind

def equation (code : ℕ) (x : Finset Site) := eval 6 code (slot x)

theorem equation_degree (code : ℕ) : DegreeLE (equation code) 2 := by
  apply Cost.degree
  apply eval_cost
  intro i hi
  unfold slot
  by_cases h : 0 < i ∧ i ≤ 5
  · simp only [dite_eq_left h]
    exact ((LinearForm.const _).add (LinearForm.bit _ _)).cost
  simp only [dite_eq_right h]
  exact (LinearForm.const _).cost

def left : ℕ := 0xc8d0e09199eae3abac
def right : ℕ := 0x8890d8d9e9a2aaa3ec

theorem equations_good {x : Finset Site} (h : table x ≠ 0) :
    diagonal x ∧ equation left x = 0 ∧ equation right x = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ support by simpa [table] using h)
  refine ⟨diagonal_point _,?_⟩
  rw [equation,equation,accepted,slot_point]
  revert i
  decide +kernel

theorem equations_bad (j : Fin 20) :
    (equation left (rejected j) = 0 ↔ j = 0 ∨ j = 19) ∧
    (equation right (rejected j) = 0 ↔ j = 1 ∨ j = 18) := by
  rw [equation,equation,rejected,slot_point]
  revert j
  decide +kernel

theorem best_single (x : Finset Site) :
    diagonal x ∧ equation left x = 0 ↔ table x ≠ 0 ∨ x = rejected 0 ∨ x = rejected 19 := by
  constructor
  · rintro ⟨h,e⟩
    rcases diagonal_cases h with ok|⟨j,rfl⟩
    · exact Or.inl ok
    rcases (equations_bad j).1.mp e with rfl|rfl <;> simp
  rintro (a|rfl|rfl)
  · exact ⟨(equations_good a).1,(equations_good a).2.1⟩
  · exact ⟨diagonal_point _,(equations_bad _).1.mpr (Or.inl rfl)⟩
  exact ⟨diagonal_point _,(equations_bad _).1.mpr (Or.inr rfl)⟩

theorem both (x : Finset Site) :
    table x ≠ 0 ↔ diagonal x ∧ equation left x = 0 ∧ equation right x = 0 := by
  refine ⟨equations_good,?_⟩
  rintro ⟨h,e,z⟩
  rcases (best_single x).mp ⟨h,e⟩ with u|rfl|rfl
  · exact u
  · exact (show ¬ ((0:Fin 20) = 1 ∨ (0:Fin 20) = 18) by decide) ((equations_bad _).2.mp z) |>.elim
  exact (show ¬ ((19:Fin 20) = 1 ∨ (19:Fin 20) = 18) by decide) ((equations_bad _).2.mp z) |>.elim

theorem degree_exact : ∀ d < 7, ¬ DegreeLE table d :=
  degree.tight (m := 3) (by simp [Site]) (by rw [weight_eq]; decide) (by rw [weight_eq]; decide)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
