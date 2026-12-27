import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityBalls

/-!
# Measuring only changes that can actually occur

Restricting a directed family to the feasible inputs of a history may
remove important comparisons. The least potential bound is the largest
number of reply changes on a directed path in that restriction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

variable {B : Balls X} {q : X → Y}

/-- Each step is allowed any finite cost and must change the reply. -/
inductive Changes (B : Balls X) (q : X → Y) : X → ℕ → Prop
  | zero (x : X) : Changes B q x 0
  | step {x y : X} {r k : ℕ} (go : B.near x r y) (ne : q y ≠ q x)
      (rest : Changes B q y k) : Changes B q x (k+1)

def Limited (B : Balls X) (q : X → Y) (m : ℕ) :=
  ∀ x k, Changes B q x k → k ≤ m

theorem Changes.bound {x : X} (h : Changes B q x k) {score : X → ℕ} (f : Falls B q score) :
    k ≤ score x := by
  induction h with
  | zero => exact Nat.zero_le _
  | step go ne _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (f go ne))

theorem limited_iff :
    Limited B q m ↔ ∃ score, Falls B q score ∧ ∀ x, score x ≤ m := by
  constructor
  · intro h
    have maxed : ∀ x, ∃ i, Changes B q x i ∧ ∀ k, Changes B q x k → k ≤ i := by
      intro x
      let S := (range (m + 1)).filter (Changes B q x)
      have ne : S.Nonempty :=
        ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos m), .zero x⟩⟩
      exact ⟨S.max' ne, (mem_filter.mp (max'_mem S ne)).2, fun k hk =>
        le_max' S k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (h x k hk)), hk⟩)⟩
    choose score spec greatest using maxed
    exact ⟨score, fun x y _ go ne => greatest x _ (.step go ne (spec y)),
      fun x => h x _ (spec x)⟩
  rintro ⟨score, f, le⟩ x k hk
  exact (hk.bound f).trans (le x)

/-- Keep only comparisons within U. Outside U every point is isolated. -/
def within (B : Balls X) (U : X → Prop) : Balls X where
  near x n y := B.near x n y ∧ (x = y ∨ U x ∧ U y)
  refl x n := ⟨B.refl x n, .inl rfl⟩
  join := by
    rintro x y z a b c ⟨h, rfl|⟨hx, hy⟩⟩ ⟨k, hz⟩ le
    · exact ⟨B.join h k le, hz⟩
    · rcases hz with rfl | hz
      · exact ⟨B.join h k le, .inr ⟨hx, hy⟩⟩
      · exact ⟨B.join h k le, .inr ⟨hx, hz.2⟩⟩

theorem restricted_subball {U : X → Prop} (h : Limited (within B U) q m) (x : X) (n : ℕ)
    (hu : ∀ y, B.near x n y → U y) :
    ∃ z, B.near x (n - n / (m + 1)) z ∧
      ∀ y, B.near z (n / (m + 1)) y → U y ∧ q y = q z := by
  obtain ⟨_, f, b⟩ := limited_iff.mp h
  obtain ⟨z, ⟨hz, _⟩, stable⟩ := subball _ f x (b x) n
  refine ⟨z, hz, fun y hy => ?_⟩
  have uz := hu z (B.widen hz (Nat.sub_le _ _))
  have uy := hu y (B.join hz hy (by have := Nat.div_le_self n (m + 1); omega))
  exact ⟨uy, stable y ⟨hy, .inr ⟨uz, uy⟩⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
