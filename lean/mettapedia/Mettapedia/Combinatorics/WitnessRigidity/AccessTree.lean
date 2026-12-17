import Mettapedia.Combinatorics.WitnessRigidity.AccessTradeoff

/-!
# Adaptive queries with a shared transcript

The public store has cells indexed by J. A private question may be
any Boolean predicate on the entire additional label. A bit probe into
that label is a special case. For a fixed public store all possible
labels can be handled by following just one child of a public query,
and both children of a private query.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

inductive Tree (J H Y : Type*) where
  | leaf (value : Y)
  | cell (i : J) (yes no : Tree J H Y)
  | test (q : H → Bool) (yes no : Tree J H Y)

namespace Tree

variable {X J H K Y : Type*} [Field K] {V : Set (X → K)}
  {c : X → J → Bool} {e d : ℕ}

def eval (z : J → Bool) (h : H) : Tree J H Y → Y
  | .leaf y => y
  | .cell i a b => if z i then a.eval z h else b.eval z h
  | .test q a b => if q h then a.eval z h else b.eval z h

def depth : Tree J H Y → ℕ
  | .leaf _ => 0
  | .cell _ a b | .test _ a b => max a.depth b.depth + 1

def probes : Tree J H Y → ℕ
  | .leaf _ => 0
  | .cell _ a b => max a.probes b.probes + 1
  | .test _ a b => max a.probes b.probes

def visits : Tree J H Y → ℕ
  | .leaf _ => 0
  | .cell _ a b => max a.visits b.visits + 1
  | .test _ a b => a.visits + b.visits

theorem visits_le (t : Tree J H Y) (le : t.depth ≤ d+1) : t.visits ≤ 2^d := by
  induction d generalizing t with
  | zero =>
    have bot (a : Tree J H Y) (h : a.depth ≤ 0) : a.visits = 0 := by
      cases a <;> simp [depth,visits] at *
    cases t with
    | leaf => simp [visits]
    | cell i a b | test i a b =>
      simp only [depth,Nat.succ_le_succ_iff,max_le_iff] at le
      simp [visits,bot a le.1,bot b le.2]
  | succ d ih =>
    cases t with
    | leaf => simp [visits]
    | cell i a b | test i a b =>
      simp only [depth,Nat.succ_le_succ_iff,max_le_iff] at le
      have := Nat.two_pow_pos d
      have aa := ih a le.1
      have bb := ih b le.2
      rw [visits,pow_succ]
      omega

theorem chart (t : Tree J H Y) (cheap : ∀ j, Local V e (fun x => c x j)) :
    Local V (t.visits*e) (fun x h => t.eval (c x) h) := by
  induction t with
  | leaf y => simpa [eval,visits] using (Local.fixed (V := V) (fun _ : H => y))
  | test q a b aa bb =>
    rw [visits,Nat.add_mul]
    apply (aa.joint bb).post
    intro x y he
    obtain ⟨eq,eq'⟩ := Prod.mk.inj he
    exact funext fun h => by simp only [eval,congrFun eq h,congrFun eq' h]
  | cell i a b aa bb =>
    let d := max a.visits b.visits * e
    have l := aa.mono (show a.visits*e ≤ d from Nat.mul_le_mul_right _ (le_max_left _ _))
    have r := bb.mono (show b.visits*e ≤ d from Nat.mul_le_mul_right _ (le_max_right _ _))
    rw [visits,Nat.succ_mul,add_comm]
    intro x
    by_cases h : c x i = true
    · obtain ⟨p,hp,nz,fix⟩ := ((cheap i).joint l) x
      refine ⟨p,hp,nz,fun y ne => ?_⟩
      obtain ⟨eq,eq'⟩ := Prod.mk.inj (fix y ne)
      exact funext fun u => by simp [eval,eq,h,congrFun eq' u]
    obtain ⟨p,hp,nz,fix⟩ := ((cheap i).joint r) x
    refine ⟨p,hp,nz,fun y ne => ?_⟩
    obtain ⟨eq,eq'⟩ := Prod.mk.inj (fix y ne)
    exact funext fun u => by simp [eval,eq,h,congrFun eq' u]

open Observation

theorem fixed (t : Tree J H Y) (f : Y → K) (h : H)
    (cheap : ∀ j, (fun x => if c x j then (1:K) else 0) ∈ power V e) :
    (fun x => f (t.eval (c x) h)) ∈ power V (t.probes*e) := by
  induction t with
  | leaf y => exact constant (f y)
  | test q a b aa bb =>
    rw [probes]
    by_cases hz : q h = true
    · simp only [eval,hz,↓reduceIte]
      exact power_mono (Nat.mul_le_mul_right e (le_max_left _ _)) aa
    simp only [eval,hz]
    exact power_mono (Nat.mul_le_mul_right e (le_max_right _ _)) bb
  | cell i a b aa bb =>
    rw [probes,Nat.succ_mul]
    have l := power_mono (Nat.mul_le_mul_right e (le_max_left a.probes b.probes)) aa
    have r := power_mono (Nat.mul_le_mul_right e (le_max_right a.probes b.probes)) bb
    have u := Submodule.add_mem _ (multiply l (cheap i))
      (multiply r ((power V e).sub_mem (constant 1) (cheap i)))
    convert u using 1
    ext x
    by_cases m : c x i = true <;> simp [eval,m]

end Tree
end Mettapedia.Combinatorics.WitnessRigidity.Access
