module

public import Mettapedia.GSLT.Amplitude.GradedDenotation

/-!
# Adding equal answers up early changes no later sum

A program run lists its answers one by one, each with the weight of the way that led to it: a
list of pairs, in which the same answer may stand many times. What is meant is the sum, an
element of the free semimodule `Ans K X`. This file relates the two.

* `sums` adds equal answers up. It turns choice into a sum (`sums_append`), a factor into
  scaling (`sums_scaleWays`) and going on from every way into the monad's bind
  (`sums_bindWays`), and it does not see the order (`sums_perm`).
* **Equal answers may be added up at any point** (`sums_bindWays_congr`): two runs with the same
  sums have the same sums after every continuation.
* **`count` steps from every way are the budgeted denotation** `T^β |P⟩` (`sums_steps`,
  `sums_steps_single`), and so are `count` steps with equal answers added up before each of them
  (`sums_stepsMerging`). The number of ways may double with every step while there is one answer
  (`length_steps_twofold`), so merging is what makes many steps affordable.
* An ordinary run is the case where every way weighs one: over `ℕ` its sums are the bag of its
  answers (`sums_ones`); where one and one is one they are a set (`add_self_of_one_add_one`).
* `shares` divides by the total. **Shares may be taken early** (`shares_bind_shares`): the
  shares of what follows from the shares are the shares of what follows.

So a program that reads weighted answers may merge them, take steps from the merged ones and
work with shares in between, and what it reads at the end is the same.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.WaysAndSums

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans)

variable {X Y : Type*}

section Semiring

variable {K : Type*} [Semiring K]

/-- Equal answers added up. -/
noncomputable def sums (ways : List (X × K)) : Ans K X :=
  (ways.map fun way => Finsupp.single way.1 way.2).sum

@[simp] theorem sums_nil : sums ([] : List (X × K)) = 0 := rfl

@[simp] theorem sums_cons (way : X × K) (ways : List (X × K)) :
    sums (way :: ways) = Finsupp.single way.1 way.2 + sums ways := rfl

/-- Choice between two runs is a sum. -/
theorem sums_append (A B : List (X × K)) : sums (A ++ B) = sums A + sums B := by
  simp [sums]

/-- The order in which a run finds its answers does not matter. -/
theorem sums_perm {A B : List (X × K)} (same : A.Perm B) : sums A = sums B :=
  (same.map _).sum_eq

/-- Every way weighs `c` times as much. -/
def scaleWays (c : K) (ways : List (X × K)) : List (X × K) :=
  ways.map fun way => (way.1, c * way.2)

theorem sums_scaleWays (c : K) (ways : List (X × K)) :
    sums (scaleWays c ways) = c • sums ways := by
  induction ways with
  | nil => simp [scaleWays]
  | cons way ways ih =>
      rw [scaleWays, List.map_cons, sums_cons, ← scaleWays, ih, sums_cons, smul_add,
        Finsupp.smul_single, smul_eq_mul]

/-- A run that goes on from every way by itself: the weights along a way multiply. -/
def bindWays (ways : List (X × K)) (next : X → List (Y × K)) : List (Y × K) :=
  ways.flatMap fun way => scaleWays way.2 (next way.1)

/-- **Adding up at the end is adding up at every step.** -/
theorem sums_bindWays (ways : List (X × K)) (next : X → List (Y × K)) :
    sums (bindWays ways next) = Ans.bind (sums ways) fun x => sums (next x) := by
  induction ways with
  | nil => simp [bindWays]
  | cons way ways ih =>
      rw [bindWays, List.flatMap_cons, sums_append, ← bindWays, ih, sums_scaleWays, sums_cons,
        Ans.add_bind, Ans.single_bind]

/-- **Equal answers may be added up at any point**: runs with the same sums have the same sums
after every continuation. -/
theorem sums_bindWays_congr {A B : List (X × K)} (same : sums A = sums B)
    (next : X → List (Y × K)) : sums (bindWays A next) = sums (bindWays B next) := by
  rw [sums_bindWays, sums_bindWays, same]

/-- Two ways and their sum are different runs with the same sums. -/
theorem sums_forget_ways (x : X) :
    sums [(x, (1 : K)), (x, 1)] = sums [(x, 1 + 1)] ∧ [(x, (1 : K)), (x, 1)] ≠ [(x, 1 + 1)] := by
  constructor
  · simp [← Finsupp.single_add]
  · simp

/-- Where one and one is one, the sums are sets: an answer found twice is found. -/
theorem add_self_of_one_add_one (idempotent : (1 : K) + 1 = 1) (A : Ans K X) : A + A = A := by
  ext x
  rw [Finsupp.add_apply, ← one_mul (A x), ← add_mul, idempotent]

/-- The sum of all weights. -/
noncomputable def total (A : Ans K X) : K := A.sum fun _ weight => weight

theorem total_smul (c : K) (A : Ans K X) : total (c • A) = c * total A := by
  rw [total, Finsupp.sum_smul_index (by simp), total, Finsupp.mul_sum]

end Semiring

/-- An ordinary run is the case where every way weighs one: counted, its answers are a bag. -/
theorem sums_ones [DecidableEq X] (answers : List X) :
    sums (answers.map fun x => (x, (1 : ℕ))) = Multiset.toFinsupp (answers : Multiset X) := by
  induction answers with
  | nil => simp
  | cons x answers ih =>
      rw [List.map_cons, sums_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
        Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-! ## Steps -/

section Steps

variable {K : Type*} [CommSemiring K]

/-- `count` steps from every way by itself. -/
def steps (next : X → List (X × K)) : ℕ → List (X × K) → List (X × K)
  | 0, ways => ways
  | count + 1, ways => steps next count (bindWays ways next)

/-- The same steps, where `merge` may add equal answers up before each of them. -/
def stepsMerging (merge : List (X × K) → List (X × K)) (next : X → List (X × K)) :
    ℕ → List (X × K) → List (X × K)
  | 0, ways => ways
  | count + 1, ways => stepsMerging merge next count (bindWays (merge ways) next)

/-- **Merging before every step loses nothing**: with equal answers added up on the way or not,
the steps sum up to the iterated transfer operator. -/
theorem sums_stepsMerging {merge : List (X × K) → List (X × K)}
    (keeps : ∀ ways, sums (merge ways) = sums ways) (next : X → List (X × K)) (count : ℕ)
    (ways : List (X × K)) :
    sums (stepsMerging merge next count ways) =
      (advance fun x => sums (next x))^[count] (sums ways) := by
  induction count generalizing ways with
  | zero => rfl
  | succ count ih =>
      rw [stepsMerging, ih, sums_bindWays, keeps, Function.iterate_succ_apply]
      rfl

/-- The steps from every way by itself sum up to the iterated transfer operator. -/
theorem sums_steps (next : X → List (X × K)) (count : ℕ) (ways : List (X × K)) :
    sums (steps next count ways) = (advance fun x => sums (next x))^[count] (sums ways) := by
  induction count generalizing ways with
  | zero => rfl
  | succ count ih =>
      rw [steps, ih, sums_bindWays, Function.iterate_succ_apply]
      rfl

/-- **What the steps from one place sum up to is its budgeted denotation** `T^β |P⟩`. -/
theorem sums_steps_single (next : X → List (X × K)) (count : ℕ) (P : X) :
    sums (steps next count [(P, 1)]) = denote (fun x => sums (next x)) count P := by
  rw [sums_steps, denote]
  simp [Ans.pure]

/-- Two ways from every place to the next one. -/
def twofold (place : ℕ) : List (ℕ × ℕ) := [(place + 1, 1), (place + 1, 1)]

/-- With two ways from every place, the ways double with every step. -/
theorem length_steps_twofold (count : ℕ) (ways : List (ℕ × ℕ)) :
    (steps twofold count ways).length = 2 ^ count * ways.length := by
  have doubled (ways : List (ℕ × ℕ)) : (bindWays ways twofold).length = 2 * ways.length := by
    induction ways with
    | nil => rfl
    | cons way ways ih =>
        rw [bindWays, List.flatMap_cons, List.length_append, ← bindWays, ih, List.length_cons]
        simp only [scaleWays, twofold, List.length_map, List.length_cons, List.length_nil]
        ring
  induction count generalizing ways with
  | zero => simp [steps]
  | succ count ih => rw [steps, ih, doubled]; ring

end Steps

/-! ## Shares -/

section Shares

variable {K : Type*} [Field K]

/-- Every weight divided by the total. -/
noncomputable def shares (A : Ans K X) : Ans K X := (total A)⁻¹ • A

theorem shares_smul {c : K} (nonzero : c ≠ 0) (A : Ans K X) : shares (c • A) = shares A := by
  rw [shares, total_smul, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ nonzero,
    mul_one, shares]

theorem total_shares {A : Ans K X} (nonzero : total A ≠ 0) : total (shares A) = 1 := by
  rw [shares, total_smul, inv_mul_cancel₀ nonzero]

/-- **Shares may be taken early**: the shares of what follows from the shares are the shares of
what follows. -/
theorem shares_bind_shares {A : Ans K X} (nonzero : total A ≠ 0) (next : X → Ans K Y) :
    shares (Ans.bind (shares A) next) = shares (Ans.bind A next) := by
  have early : Ans.bind (shares A) next = (total A)⁻¹ • Ans.bind A next := Ans.smul_bind _ _ _
  rw [early, shares_smul (inv_ne_zero nonzero)]

end Shares

end Mettapedia.GSLT.Amplitude.WaysAndSums
