import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadOverlap

/-!
# Double counting incidences and intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


def degree (G : Finset I) (Z : I → Finset J) (x : J) :=
  (G.filter fun i => x ∈ Z i).card

def entry (T : Finset J) (x : J) : ℕ := if x ∈ T then 1 else 0

theorem degree_eq (G : Finset I) (Z : I → Finset J) (x : J) :
    degree G Z x = ∑ i ∈ G, entry (Z i) x := by rw [degree,card_filter]; rfl

variable [Fintype J]

theorem entry_card (T : Finset J) : ∑ x, entry T x = T.card := by simp [entry]

theorem inter_eq (X Y : Finset J) :
    (X ∩ Y).card = ∑ x, entry X x * entry Y x := by
  rw [← entry_card]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ X <;> simp [entry,hx]

theorem weight_eq (G : Finset I) (Z : I → Finset J) :
    weight G Z = ∑ x, degree G Z x := by
  simp_rw [degree_eq]
  rw [sum_comm (s := (univ : Finset J))]
  simp_rw [entry_card]
  rfl

theorem overlap_eq (G H : Finset I) (Z F : I → Finset J) :
    overlap G H Z F = ∑ x, degree G Z x * degree H F x := by
  simp_rw [overlap,inter_eq,degree_eq,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl fun _ _ => sum_comm

def loads (L : Finset (Finset I × Finset J)) (φ : Finset I × Finset J → I → Finset J)
    (x : J) := ∑ P ∈ L, degree P.1 (φ P) x

theorem gram (L : Finset (Finset I × Finset J)) (φ : Finset I × Finset J → I → Finset J) :
    ∑ P ∈ L, ∑ Q ∈ L, overlap P.1 Q.1 (φ P) (φ Q) = ∑ x, (loads L φ x)^2 := by
  simp_rw [overlap_eq,loads,sq,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem remaining_sq (Z : I → Finset J) (L : Finset (Finset I × Finset J)) :
    (remaining Z L)^2 ≤ Fintype.card J *
      ∑ P ∈ L, ∑ Q ∈ L, overlap P.1 Q.1 (outside Z P.2) (outside Z Q.2) := by
  let φ := fun P : Finset I × Finset J => outside Z P.2
  have he : remaining Z L = ∑ x, loads L φ x := by
    simp_rw [remaining,weight_eq,loads]
    exact sum_comm
  rw [he,gram L φ]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) (loads L φ)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
