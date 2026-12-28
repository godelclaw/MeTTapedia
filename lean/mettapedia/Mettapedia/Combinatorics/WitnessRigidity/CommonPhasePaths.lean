import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseTrace

/-!
# Least feasible labels for paths with order-preserving transition costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

abbrev Charges (X : Type*) := X → X → (ℕ → ℕ) → Prop

variable {E : Charges X} {u : X → ℕ} {a b d k : ℕ} {x y : X}

def Stable (E : Charges X) := ∀ ⦃x y c⦄, E x y c → Monotone c
def Allows (E : Charges X) (u : X → ℕ) := ∀ ⦃x y c⦄, E x y c → c (u x) ≤ u y

inductive Path (E : Charges X) : X → ℕ → Prop
  | start (x : X) : Path E x 0
  | step {x y a c} (p : Path E x a) (e : E x y c) : Path E y (c a)

def least (E : Charges X) (x : X) := sSup {a | Path E x a}

theorem Path.lower (h : Path E x a) (he : Stable E) (hu : Allows E u) : a ≤ u x := by
  induction h with
  | start => exact Nat.zero_le _
  | step _ e ih => exact (he e ih).trans (hu e)

theorem least_mem (h : ∀ ⦃a⦄, Path E x a → a < b) : Path E x (least E x) :=
  Nat.sSup_mem (s := {a | Path E x a}) ⟨0,.start x⟩ ⟨b,fun _ ha => (h ha).le⟩

theorem least_spec (h : ∀ ⦃x a⦄, Path E x a → a < b) :
    Allows E (least E) ∧ ∀ x, least E x < b := by
  have hm (x) := least_mem (x := x) (fun _ ha => h ha)
  refine ⟨?_,fun x => h (hm x)⟩
  intro x y c hc
  exact le_csSup (s := {a | Path E y a}) ⟨b,fun _ ha => (h ha).le⟩ ((hm x).step hc)

theorem least_allowed (he : Stable E) (hu : Allows E u) : least E ≤ u := by
  intro x
  exact (least_mem (b := u x + 1) (fun _ h => Nat.lt_succ_of_le (h.lower he hu))).lower he hu

theorem labels_iff (he : Stable E) : (∃ u, Allows E u ∧ ∀ x, u x < b) ↔
    ∀ ⦃x a⦄, Path E x a → a < b := by
  constructor
  · rintro ⟨u,hu,h⟩ x a p
    exact lt_of_le_of_lt (p.lower he hu) (h x)
  exact fun h => ⟨_,least_spec h⟩

/-- Scale zero charges one strict change. A positive scale charges two
boundaries of half the block size, even if the first boundary is close. -/
def jump : ℕ → ℕ → ℕ
  | 0, a => a+1
  | d+1, a => (a / 2^d + 2)*2^d

theorem jump_iff : jump (d+1) a ≤ b ↔ a / 2^d + 2 ≤ b / 2^d :=
  (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) d)).symm

theorem jump_mono (d : ℕ) : Monotone (jump d) := by
  cases d with
  | zero => exact fun _ _ h => Nat.succ_le_succ h
  | succ d =>
    exact fun _ _ h => Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right h) _)

@[simp] theorem jump_zero (a : ℕ) : jump 0 a = a+1 := rfl

theorem order_matters :
    jump 0 (jump 1 (jump 2 (jump 0 0))) < 2^3 ∧
    2^3 ≤ jump 0 (jump 0 (jump 2 (jump 1 0))) := by decide

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
