import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesAlphabet

/-!
# Counting distinct outputs under adaptive control

The next batch can depend arbitrarily on the entire visible history.
Each batch uses the raw input and its own shared negations. Only the
reported bits cross a round boundary.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

def budget (a : List Batch) : ℕ := (a.map Batch.size).prod

@[simp] theorem budget_nil : budget [] = 1 := rfl
@[simp] theorem budget_cons (b : Batch) (a : List Batch) :
    budget (b :: a) = b.size * budget a := rfl

theorem budget_pos (a : List Batch) : 0 < budget a := by
  induction a with
  | nil => exact Nat.one_pos
  | cons b a ih => exact Nat.mul_pos b.pos ih

inductive Plan (R : X → X → Prop) (V : Type*) where
  | stop (v : V)
  | ask (b : Batch) (q : X → Bits b.bits) (gate : Gates b.gates R q)
      (next : Bits b.bits → Plan R V)

namespace Plan

def path : Plan R V → X → List Batch
  | .stop _, _ => []
  | .ask b q _ next, x => b :: (next (q x)).path x

def output : Plan R V → X → V
  | .stop v, _ => v
  | .ask _ q _ next, x => (next (q x)).output x

variable [DecidableEq V]

/-- Apply the product bound to a restriction. Equal replies can reappear
after distinct replies. Gather the whole fibre before recursing. -/
theorem count (p : Plan R V) {s : Finset X} (cmp : Comparable R s)
    (bound : ∀ x ∈ s, budget (p.path x) ≤ n) : (s.image p.output).card ≤ n := by
  induction p generalizing s n with
  | stop v =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x, hx⟩ := h
    have le : 1 ≤ n := bound x hx
    refine le_trans (b := ({v} : Finset V).card) (card_le_card ?_) (by simpa using le)
    intro w hw
    obtain ⟨u, _, rfl⟩ := mem_image.mp hw
    exact mem_singleton_self v
  | ask b q gate next ih =>
    let D := s.image q
    let F (z : Bits b.bits) := s.filter (fun x => q x = z)
    let T (z : Bits b.bits) := (F z).image (next z).output
    have small (z) : (T z).card ≤ n / b.size := by
      apply ih z (fun x hx y hy => cmp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      intro x hx
      obtain ⟨mem, eq⟩ := mem_filter.mp hx
      have le := bound x mem
      rw [path, eq, budget_cons, Nat.mul_comm] at le
      exact (Nat.le_div_iff_mul_le b.pos).mpr le
    have sub : s.image (Plan.ask b q gate next).output ⊆ D.biUnion T := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨q x, mem_image_of_mem q hx,
        mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩
    refine (card_le_card sub).trans ((card_biUnion_le).trans ?_)
    calc
      _ ≤ ∑ _ ∈ D, n / b.size := sum_le_sum (fun z _ => small z)
      _ = D.card * (n / b.size) := by simp
      _ ≤ b.size * (n / b.size) := Nat.mul_le_mul_right _ (gate.bound (b := b) cmp)
      _ ≤ n := Nat.mul_div_le _ _

theorem realized (p : Plan R V) {s : Finset X} (cmp : Comparable R s) (ne : s.Nonempty) :
    ∃ x ∈ s, (s.image p.output).card ≤ budget (p.path x) := by
  obtain ⟨x, hx, best⟩ := exists_max_image s (fun x => budget (p.path x)) ne
  exact ⟨x, hx, p.count cmp best⟩

end Plan

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
