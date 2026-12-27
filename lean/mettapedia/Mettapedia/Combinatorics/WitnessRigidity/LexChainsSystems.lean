import Mettapedia.Combinatorics.WitnessRigidity.LexChainsRows

/-!
# Balanced systems of sections of a rank map

One section meets each rank once, in increasing order. In a balanced
family each point at a rank is visited equally often up to one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

variable [PartialOrder X] [LinearOrder A] [Fintype I]

def level [Fintype X] (r : X → A) (a : A) :=
  univ.filter (fun x => r x = a)

noncomputable def visitors (r : X → A) (c : I → A → X) (x : X) :=
  univ.filter (fun i => c i (r x) = x)

structure Family (r : X → A) (c : I → A → X) : Prop where
  section_at : ∀ i a, r (c i a) = a
  order : ∀ i, Monotone (c i)
  near : ∀ x y, r x = r y → (visitors r c x).card ≤ (visitors r c y).card + 1

/-- All finite multiplicities are admitted. -/
structure System (r : X → A) : Prop where
  strict : StrictMono r
  supply : ∀ (I : Type) [Fintype I], ∃ c : I → A → X, Family r c

variable {r : X → A} {c : I → A → X}

omit [PartialOrder X] [LinearOrder A] in
theorem mem_visitors {x : X} {i : I} :
    i ∈ visitors r c x ↔ c i (r x) = x := by simp [visitors]

theorem Family.strict (h : Family r c) (i : I) : StrictMono (c i) := by
  intro a b lt
  exact lt_of_le_of_ne (h.order i lt.le) (fun eq =>
    lt.ne ((h.section_at i a).symm.trans ((congrArg r eq).trans (h.section_at i b))))

theorem Family.total [Fintype X] (h : Family r c) (a : A) :
    ∑ x ∈ level r a, (visitors r c x).card = Fintype.card I := by
  have maps : (↑(univ : Finset I) : Set I).MapsTo (fun i => c i a) (level r a) :=
    fun i _ => mem_filter.mpr ⟨mem_univ _, h.section_at i a⟩
  rw [← card_univ, card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl fun x hx => by
    have e : r x = a := (mem_filter.mp hx).2
    simp only [visitors, e]

theorem Family.level_count [Fintype X] (h : Family r c) (a : A) (k : ℕ) :
    ∑ x ∈ level r a, min (visitors r c x).card k =
      min (Fintype.card I) ((level r a).card * k) := by
  rw [pooled (level r a) (fun x => (visitors r c x).card)
    (fun x hx y hy => h.near x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) k,
    h.total]

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
