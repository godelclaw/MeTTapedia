import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionMinima

/-!
# The full tail at residue two is binary without side information
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}


theorem Tight.repeat_at (h : Tight V d) (i : I) : ∃ j, 1 < (contact V i j).card := by
  by_contra! h'
  have he := sum_le_sum (s := univ.erase i) (fun j _ => h' j)
  rw [count_contacts,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] at he
  have hh (t : ↥V) := h.rows _ t.property
  simp only [hh,sum_const,smul_eq_mul,h.degree] at he
  have := h.size
  omega

theorem Tight.no_singleton (h : Tight V d) (i : I) : ({i} : Finset I) ∉ V := by
  intro hi
  have := h.rows _ hi
  simp at this

theorem Tight.cost (h : Tight V d) (i : I) :
    cost V i = d-2 ∨ cost V i = d-1 := by
  obtain ⟨j,hj⟩ := h.repeat_at i
  have hu := repeated_shortens (h.no_singleton i) hj
  have hl := cost_lower h.cover (by decide : 2 ≤ 4) (fun _ ht => (h.rows _ ht).le)
    (h.no_singleton i)
  rw [h.degree] at hu hl
  have := h.size
  omega

def bit (d : ℕ) (V : Finset (Finset I)) (i : I) : Bool := decide (cost V i = d-2)
def tailValue (d t : ℕ) (b : Bool) : ℕ := d-(if b then 2 else 1)-t

theorem Tight.tail (h : Tight V d) (i : I) (ht : 2 ≤ t) :
    visible V i t = tailValue d t (bit d V i) := by
  have := h.size
  rw [linear h.cover (by decide : 2 ≤ 4) (fun _ hu => (h.rows _ hu).le)
    (h.no_singleton i) (by rw [h.degree]; omega)]
  have he := h.cost i
  simp only [tailValue,bit,decide_eq_true_eq]
  split <;> omega

theorem tail_injective (hu : t+2 ≤ d) :
    Function.Injective (tailValue d t) := by
  intro b c he
  cases b <;> cases c <;> simp [tailValue] at he ⊢ <;> omega

theorem Family.answer (C : Family I I) (h : C.label = id) (a : I → Bool)
    (i : I) (ht : 2 ≤ t) :
    visible (C.tests a) i t = tailValue C.weight t (a i) := by
  rw [(C.valid a).profile,h,Function.comp_apply,id_eq,curve,tailValue]
  cases a i <;> simp <;> omega

theorem Family.word (C : Family I I) (h : C.label = id) (a : I → Bool) :
    bit C.weight (C.tests a) = a := by
  funext i
  have hd := (C.valid a).large
  apply tail_injective (t := 2) (d := C.weight) (by omega)
  rw [← ((C.minimal a).tight C).tail i (by decide : 2 ≤ 2),C.answer h a i (by decide : 2 ≤ 2)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
