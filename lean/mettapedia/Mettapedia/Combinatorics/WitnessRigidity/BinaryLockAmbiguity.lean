import Mettapedia.Combinatorics.WitnessRigidity.GapFiber

/-!
# Nonuniform ambiguity allowances in families of partitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y V K : Type*} [Fintype X] [Fintype Y] [Fintype K]
variable {Z : X → Type*} [∀ x, Fintype (Z x)]
variable {U : X → Prop} {p : ∀ x, Y → Z x} {F : K → Y → Prop}
variable {u : X} {d : Y} {a : K → ℕ} {j : K}

def cells (f : Y → V) (P : Y → Prop) (z : V) :=
  univ.filter (fun y => P y ∧ f y = z)

theorem mem_cells {f : Y → V} {P : Y → Prop} {z : V} :
    d ∈ cells f P z ↔ P d ∧ f d = z := by simp [cells]

def small (f : Y → V) (P : Y → Prop) (n : ℕ) :=
  univ.filter (fun y => P y ∧ (cells f P (f y)).card ≤ n)

theorem small_bound [Fintype V] (f : Y → V) (P : Y → Prop) (n : ℕ) :
    (small f P n).card ≤ n * Fintype.card V := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  have he (z : V) : ((small f P n).filter (fun y => f y = z)).card ≤ n := by
    rcases ((small f P n).filter (fun y => f y = z)).eq_empty_or_nonempty with h|⟨y,hy⟩
    · simp [h]
    have h' : y ∈ small f P n := (mem_filter.mp hy).1
    have he := (mem_filter.mp hy).2
    subst z
    refine le_trans (card_le_card ?_) (mem_filter.mp h').2.2
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1,he⟩
  simpa [mul_comm] using sum_le_sum (s := univ) (fun z _ => he z)

theorem avoid_small
    (p : ∀ x, Y → Z x) (F : K → Y → Prop) (a : K → ℕ) (U : X → Prop)
    (h : (∑ x ∈ univ.filter (fun x => ¬ U x),
      (∑ j, a j) * Fintype.card (Z x)) < Fintype.card Y) :
    ∃ d, ∀ x, ¬ U x → ∀ j, F j d → a j < (cells (p x) (F j) (p x d)).card := by
  let S := univ.filter (fun x => ¬ U x)
  let A (x : X) := univ.biUnion (fun j => small (p x) (F j) (a j))
  have he (x : X) : (A x).card ≤ (∑ j, a j) * Fintype.card (Z x) := by
    rw [sum_mul]
    exact card_biUnion_le.trans (sum_le_sum (fun j _ => small_bound ..))
  have hh : (S.biUnion A).card < (univ : Finset Y).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun x _ => he x))) h
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨d,fun x hx j hj => lt_of_not_ge (fun hn => hd ?_)⟩
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,
    mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj,hn⟩⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
