import Mettapedia.Combinatorics.WitnessRigidity.PortLineCharts

/-!
# Using many large faces while paying only for the charts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead PrivateFaces Priced
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y L A K C : Type*} [Fintype L] [Fintype A] [Fintype Y]
variable {φ : (A → L) → Equiv.Perm Y} {R : Y → X → Y → Prop}
variable {l r : ℕ}

def Embeds (R : Y → X → Y → Prop) (φ : (A → L) → Equiv.Perm Y) (l : ℕ) (x : X) :=
  ∃ S ∈ faces A l, ∀ b z w, agrees (univ \ S) z w → R (φ z b) x (φ w b)

def entries (R : Y → X → Y → Prop) (P : Y → Prop) (d : Y) (x : X) :=
  univ.filter (fun y => P y ∧ R d x y)

def exceptional (R : Y → X → Y → Prop) (φ : (A → L) → Equiv.Perm Y) (l : ℕ)
    (P : Y → Prop) (r : ℕ) :=
  univ.filter (fun d => P d ∧ ∃ x, Embeds R φ l x ∧ (entries R P d x).card ≤ r)

theorem mem_entries {P : Y → Prop} {d y : Y} {x : X} :
    y ∈ entries R P d x ↔ P y ∧ R d x y := by simp [entries]

omit [Fintype L] in
theorem mem_exceptional {P : Y → Prop} {d : Y} :
    d ∈ exceptional R φ l P r ↔ P d ∧ ∃ x, Embeds R φ l x ∧ (entries R P d x).card ≤ r := by
  simp [exceptional]

theorem one_chart (R : Y → X → Y → Prop) (l : ℕ) (P : Y → Prop) (r : ℕ)
    (b : L) (hq : Fintype.card L = 256)
    (hi : ∀ a, Function.Injective (fun w => φ w a)) :
    2^l * (exceptional R φ l P r).card ≤ Fintype.card Y * r := by
  apply spread φ _ b (scarce b hq (A := A) (l := l)).le
  intro a z hz
  obtain ⟨_,x,⟨S,hs,hh⟩,he⟩ := (mem_filter.mp (mem_filter.mp hz).2).2
  refine ⟨S,hs,le_trans (card_le_card_of_injOn (fun w => φ w a) ?_ (hi a).injOn) he⟩
  intro w hw
  obtain ⟨hm,ha⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hm).2).2.1,hh a z w ha⟩

variable [Fintype K] [Fintype C] [Nonempty Y]

theorem cover {B : C → K → Finset Y} {a : K → ℕ}
    (h : ∀ c j, 2^l * (B c j).card ≤ Fintype.card Y * a j)
    (hk : Fintype.card C * (∑ j, a j) < 2^l) :
    ∃ d, ∀ c j, d ∉ B c j := by
  let T (c) := univ.biUnion (B c)
  have he (c) : 2^l * (T c).card ≤ Fintype.card Y * (∑ j, a j) := by
    refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
    rw [mul_sum,mul_sum]
    exact sum_le_sum (fun j _ => h c j)
  have ht : (univ.biUnion T).card < (univ : Finset Y).card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^l))
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ card_biUnion_le) ?_
    rw [mul_sum,card_univ]
    refine lt_of_le_of_lt (sum_le_sum (fun c _ => he c)) ?_
    rw [sum_const,card_univ,smul_eq_mul,mul_left_comm,mul_comm (2^l)]
    exact Nat.mul_lt_mul_of_pos_left hk Fintype.card_pos
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card ht
  exact ⟨d,fun c j hm => hd (mem_biUnion.mpr ⟨c,mem_univ _,
    mem_biUnion.mpr ⟨j,mem_univ _,hm⟩⟩)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
