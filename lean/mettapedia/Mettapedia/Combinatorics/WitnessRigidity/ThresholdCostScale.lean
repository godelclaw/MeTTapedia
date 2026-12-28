import Mettapedia.Combinatorics.WitnessRigidity.ThresholdCostDual

/-!
# An ordered range of tests with common essential width
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

def atLeast (f : X → ℕ) (u : ℕ) (x : X) := decide (u ≤ f x)

structure Scale (X : Type*) where
  raw : Pool X
  value : X → ℕ
  width : ℕ
  cap : ℕ
  lo : X
  hi : X
  pos : 0 < cap
  bound : ∀ x, value x ≤ cap
  bottom : ∀ x, Seen raw lo x
  top : ∀ x, Seen raw x hi
  zero : value lo = 0
  full : value hi = cap
  size : raw.card ≤ width
  needed : ∀ t, 0 < t → t ≤ cap → Essential raw (atLeast value t) width
  higher : ∀ x t, value x ≤ t → t ≤ cap → ∃ y, Seen raw x y ∧ value y = t

variable (A : Scale X) (B : Scale Y) {k r t u : ℕ}

def cut (ht : 0 < t) (ht' : t ≤ A.cap) : Block X where
  raw := A.raw
  out := atLeast A.value t
  width := A.width
  needed := A.needed t ht ht'
  varies := ⟨A.lo,A.hi,by simp [atLeast,A.zero,A.full,ht.ne',ht']⟩

def Robust (A : Scale X) (k r : ℕ) := ∀ t (ht : 0 < t) (ht' : t ≤ A.cap),
  Hard (cut A ht ht') k r

theorem attained (ht : t ≤ A.cap) : ∃ x, A.value x = t := by
  obtain ⟨x,_,hx⟩ := A.higher A.lo t (by rw [A.zero]; omega) ht
  exact ⟨x,hx⟩

theorem one_vote (p : X → Bool) : atLeast (fun x => (p x).toNat) 1 = p := by
  funext x
  rw [Bool.eq_iff_iff,atLeast,decide_eq_true_eq]
  cases p x <;> decide

/-- Only access to a least and greatest observation is required.
A vote can be nonmonotone between these points. -/
def vote (A : Pointed X) (hi : X) (hmax : ∀ x, Seen A.raw x hi)
    (hone : A.out hi = true) : Scale X where
  raw := A.raw
  value x := (A.out x).toNat
  width := A.width
  cap := 1
  lo := A.lo
  hi := hi
  pos := Nat.zero_lt_one
  bound x := by cases A.out x <;> decide
  bottom := A.bottom
  top := hmax
  zero := by simp [A.zero]
  full := by simp [hone]
  size := A.size
  needed := by
    intro t ht ht'
    obtain rfl : t = 1 := by omega
    rw [one_vote]
    exact A.needed
  higher := by
    intro x t h h'
    by_cases he : (A.out x).toNat = t
    · exact ⟨x,self_seen _ _,he⟩
    exact ⟨hi,hmax _,by simp [hone]; omega⟩

theorem vote_robust (A : Pointed X) (hi : X) (hmax : ∀ x, Seen A.raw x hi)
    (hone : A.out hi = true) (h : Hard A.toBlock k r) : Robust (vote A hi hmax hone) k r := by
  intro t ht ht' i n hle hc
  change t ≤ 1 at ht'
  obtain rfl : t = 1 := by omega
  change Cost A.raw (atLeast (fun x => (A.out x).toNat) 1) i n at hc
  rw [one_vote] at hc
  exact h hle hc

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
