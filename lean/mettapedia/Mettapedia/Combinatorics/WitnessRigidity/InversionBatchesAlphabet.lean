import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesWires
import Mettapedia.Combinatorics.WitnessRigidity.SymmetricChainsCapacity
import Mathlib.Data.Finset.Sort

/-!
# The effective alphabet of a batch on comparable inputs

All outputs obtained along a chain belong to a union of at most
two to the power k chains. Conversely a longest such union can be
ordered to encode every point of a chain with k shared negations.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

open SymmetricChains

structure Batch where
  bits : ℕ
  gates : ℕ
  deriving DecidableEq

def Batch.size (b : Batch) := volume b.bits (2 ^ b.gates)

theorem Batch.pos (b : Batch) : 0 < b.size := by
  have le : min (2^b.gates) (b.bits.choose 0) ≤ b.size :=
    single_le_sum (f := fun i => min (2^b.gates) (b.bits.choose i))
      (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos b.bits))
  exact lt_of_lt_of_le (lt_min (Nat.two_pow_pos _) (by simp)) le

def Comparable (R : X → X → Prop) (s : Finset X) :=
  ∀ x ∈ s, ∀ y ∈ s, R x y ∨ R y x

/-- Different phases may produce identical replies. Keep one phase for
each reply before counting. -/
theorem Phases.chains {q : X → Bits m} (h : Phases R q g)
    {s : Finset X} (cmp : Comparable R s) :
    Chains (s.image q) g := by
  obtain ⟨a, ha, mono⟩ := h
  have pick : ∀ y ∈ s.image q, ∃ x ∈ s, q x = y := fun _ hy => mem_image.mp hy
  let f : Bits m → ℕ := fun y => if hy : y ∈ s.image q then a (pick y hy).choose else 0
  refine ⟨f, fun y hy => ?_, fun y hy z hz eq le => ?_⟩
  · simp only [f, dite_eq_left hy]
    exact ha _
  · simp only [f, dite_eq_left hy, dite_eq_left hz] at eq
    obtain ⟨ys, ey⟩ := (pick y hy).choose_spec
    obtain ⟨zs, ez⟩ := (pick z hz).choose_spec
    rw [← ey, ← ez] at le ⊢
    rcases cmp _ ys _ zs with c | c
    · exact (mono c).2 eq
    · exact (eq_of_subset_of_card_le ((mono c).2 eq.symm) le).symm.subset

theorem Gates.bound {b : Batch} {q : X → Bits b.bits} (h : Gates b.gates R q)
    {s : Finset X} (cmp : Comparable R s) : (s.image q).card ≤ b.size := by
  have le := (h.phases.chains cmp).upper (S := univ)
    (fun x _ => mem_powerset.mpr (subset_univ x))
  simpa only [card_univ, Fintype.card_fin, Batch.size] using le

/-- A natural code ordered by phase first, then Hamming weight. -/
def key (a : Bits m → ℕ) (x : Bits m) := (m+1) * a x + x.card

theorem key_mono {a : Bits m → ℕ} {x y : Bits m} (le : key a x ≤ key a y) :
    a x ≤ a y ∧ (a x = a y → x.card ≤ y.card) := by
  unfold key at le
  refine ⟨?_, fun eq => by rw [eq] at le; omega⟩
  by_contra! h
  have e := Nat.mul_le_mul_left (m+1) (show a y + 1 ≤ a x from h)
  rw [Nat.mul_succ] at e
  have bound : y.card ≤ m := by simpa using card_le_univ y
  omega

/-- Every input level has its own output. Decoding the replies is free. -/
theorem Batch.code (b : Batch) :
    ∃ c : Fin b.size → Bits b.bits, Function.Injective c ∧
      Gates b.gates (· ≤ ·) c := by
  obtain ⟨D, _, ⟨a, ha, mono⟩, eq⟩ := SymmetricChains.maximum
    (univ : Finset (Fin b.bits)) (2^b.gates)
  rw [card_univ, Fintype.card_fin] at eq
  have cmp {x y : Bits b.bits} (hx : x ∈ D) (hy : y ∈ D)
      (le : key a x ≤ key a y) (same : a x = a y) : x ⊆ y :=
    mono x hx y hy same ((key_mono le).2 same)
  have inj : Set.InjOn (key a) D := by
    intro x hx y hy e
    have same := le_antisymm (key_mono e.le).1 (key_mono e.ge).1
    exact Subset.antisymm (cmp hx hy e.le same) (cmp hy hx e.ge same.symm)
  have count : (D.image (key a)).card = b.size := (card_image_of_injOn inj).trans eq
  let ord := (D.image (key a)).orderEmbOfFin count
  have pick : ∀ i, ∃ x ∈ D, key a x = ord i :=
    fun i => mem_image.mp (orderEmbOfFin_mem _ _ i)
  choose c mem index using pick
  refine ⟨c, fun i j h => ord.injective (by rw [← index, ← index, h]), ?_⟩
  apply Phases.gates
  refine ⟨fun i => a (c i), fun i => ha _ (mem i), fun i j hij => ?_⟩
  have le : key a (c i) ≤ key a (c j) := by
    rw [index, index]
    exact ord.monotone hij
  exact ⟨(key_mono le).1, cmp (mem i) (mem j) le⟩

theorem Gates.pull {q : Y → Bits m} {S : Y → Y → Prop} (hq : Gates k S q) (f : X → Y)
    (mono : ∀ x y, R x y → S (f x) (f y)) : Gates k R (fun x => q (f x)) := by
  obtain ⟨a, ha, h⟩ := hq.phases
  exact Phases.gates ⟨fun x => a (f x), fun _ => ha _, fun _ _ le => h (mono _ _ le)⟩

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
