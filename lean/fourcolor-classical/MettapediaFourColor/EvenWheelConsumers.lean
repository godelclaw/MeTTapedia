import MettapediaFourColor.EvenWheelJointRepair
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Two geometric consumers of the uniform even-wheel repair

The first wheel has six petals, including an adjacent pentagon pair. The
second has eight hexagonal petals. Each disk is closed by an exterior apex.
Incidence and independence supply the joint reconstruction theorem for every
colouring of the smaller graph, rather than for one selected colouring.

The complete adjacency and cyclic-order bridge from the first disk to RSST
configuration 19 is checked separately by the accompanying program. General
geometric recognition and planar-minor transport are not asserted here.
-/

namespace FourColor.EvenWheelConsumers

open SimpleGraph Color EvenWheelJointRepair

def exterior (r : ℕ) : SimpleGraph (Option (Fin (r + 2))) where
  Adj
    | none, none => False
    | none, some _ | some _, none => True
    | some i, some j => (cycleGraph (r + 2)).Adj i j
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact (cycleGraph (r + 2)).loopless.irrefl _ h⟩
instance (r : ℕ) : DecidableRel (exterior r).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp only [exterior] <;> infer_instance

def hats (r : ℕ) : Set (Option (Fin (r + 2))) :=
  fun v => v.elim False (fun i => i.val % 2 = 0)
instance (r : ℕ) : DecidablePred (· ∈ hats r) := by
  intro v
  cases v with
  | none => exact inferInstanceAs (Decidable False)
  | some i => exact inferInstanceAs (Decidable (i.val % 2 = 0))

namespace Six

abbrev Outside := Option (Fin 10)
def neighbors : Fin 6 → List Outside :=
  ![[some 0, some 1], [some 1, some 2], [some 2, some 3, some 4],
    [some 4, some 5, some 6], [some 6, some 7, some 8], [some 8, some 9, some 0]]
def attach (i : Fin 6) : Set Outside := {v | v ∈ neighbors i}
instance (i : Fin 6) : DecidablePred (· ∈ attach i) := by
  intro v
  change Decidable (v ∈ neighbors i)
  infer_instance
def free : Fin 6 → Outside := ![some 1, some 1, some 3, some 5, some 7, some 9]

instance : DecidableRel (target (exterior 8) attach).Adj := by
  rintro (u | (_ | i)) (v | (_ | j)) <;>
    simp only [target, attach, Set.mem_ofPred_eq] <;> infer_instance

theorem independent : ∀ u ∈ hats 8, ∀ v ∈ hats 8, ¬ (exterior 8).Adj u v := by
  decide +kernel
theorem ports : ∀ i v, v ∈ attach i → v ∈ hats 8 ∨ v = free i := by decide +kernel
theorem free_attached : ∀ i, free i ∈ attach i := by decide +kernel
theorem free_outside : ∀ i, free i ∉ hats 8 := by decide +kernel
theorem incident : ∀ v ∈ hats 8, ∃ i, v ∈ attach i := by
  change ∀ v : Outside, v ∈ hats 8 → ∃ i : Fin 6, v ∈ neighbors i
  decide +kernel

theorem hub_degree : (target (exterior 8) attach).degree (.inr none) = 6 := by
  decide +kernel
theorem petal_degrees : ∀ i : Fin 6,
    (target (exterior 8) attach).degree (.inr (some i)) = if i.val < 2 then 5 else 6 := by
  decide +kernel

theorem repairs (C : (source (exterior 8) attach (hats 8)).Coloring Color) :
    ∃ full : (target (exterior 8) attach).Coloring Color,
      (∀ v, full (.inl v) = C (quotient (n := 4) (hats 8) (.inl v))) ∧
      full (.inr none) = C none :=
  reconstruct (exterior 8) attach (hats 8) free (by decide +kernel)
    independent ports free_attached free_outside C

theorem contracted_connected :
    ((target (exterior 8) attach).induce
      {u | quotient (n := 4) (hats 8) u = none}).Connected :=
  contracted_cluster_connected _ _ _ incident

theorem source_card : Fintype.card (Option {v : Outside // v ∉ hats 8}) = 7 := by
  decide +kernel
theorem target_card : Fintype.card (Vertex Outside 4) = 18 := by decide +kernel
theorem strict : Fintype.card (Option {v : Outside // v ∉ hats 8}) <
    Fintype.card (Vertex Outside 4) := strict_descent (hats 8)

end Six

namespace Eight

abbrev Outside := Option (Fin 16)
def neighbors : Fin 8 → List Outside :=
  ![[some 0, some 1, some 2], [some 2, some 3, some 4], [some 4, some 5, some 6],
    [some 6, some 7, some 8], [some 8, some 9, some 10], [some 10, some 11, some 12],
    [some 12, some 13, some 14], [some 14, some 15, some 0]]
def attach (i : Fin 8) : Set Outside := {v | v ∈ neighbors i}
instance (i : Fin 8) : DecidablePred (· ∈ attach i) := by
  intro v
  change Decidable (v ∈ neighbors i)
  infer_instance
def free : Fin 8 → Outside := ![some 1, some 3, some 5, some 7, some 9, some 11,
  some 13, some 15]

instance : DecidableRel (target (exterior 14) attach).Adj := by
  rintro (u | (_ | i)) (v | (_ | j)) <;>
    simp only [target, attach, Set.mem_ofPred_eq] <;> infer_instance

theorem independent : ∀ u ∈ hats 14, ∀ v ∈ hats 14, ¬ (exterior 14).Adj u v := by
  decide +kernel
theorem ports : ∀ i v, v ∈ attach i → v ∈ hats 14 ∨ v = free i := by decide +kernel
theorem free_attached : ∀ i, free i ∈ attach i := by decide +kernel
theorem free_outside : ∀ i, free i ∉ hats 14 := by decide +kernel
theorem incident : ∀ v ∈ hats 14, ∃ i, v ∈ attach i := by
  change ∀ v : Outside, v ∈ hats 14 → ∃ i : Fin 8, v ∈ neighbors i
  decide +kernel

theorem hub_degree : (target (exterior 14) attach).degree (.inr none) = 8 := by
  decide +kernel
theorem petal_degrees : ∀ i : Fin 8,
    (target (exterior 14) attach).degree (.inr (some i)) = 6 := by decide +kernel

theorem repairs (C : (source (exterior 14) attach (hats 14)).Coloring Color) :
    ∃ full : (target (exterior 14) attach).Coloring Color,
      (∀ v, full (.inl v) = C (quotient (n := 6) (hats 14) (.inl v))) ∧
      full (.inr none) = C none :=
  reconstruct (exterior 14) attach (hats 14) free (by decide +kernel)
    independent ports free_attached free_outside C

theorem contracted_connected :
    ((target (exterior 14) attach).induce
      {u | quotient (n := 6) (hats 14) u = none}).Connected :=
  contracted_cluster_connected _ _ _ incident

theorem source_card : Fintype.card (Option {v : Outside // v ∉ hats 14}) = 10 := by
  decide +kernel
theorem target_card : Fintype.card (Vertex Outside 6) = 26 := by decide +kernel
theorem strict : Fintype.card (Option {v : Outside // v ∉ hats 14}) <
    Fintype.card (Vertex Outside 6) := strict_descent (hats 14)

end Eight
end FourColor.EvenWheelConsumers
