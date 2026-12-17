import Mettapedia.Combinatorics.WitnessRigidity.CornerSigns

/-!
# A finite test for holes in the three-eighths catalogue

Only three types of certificate are used. A nonzero separator
excludes the point from the affine hull. A direct rectangle uses
disjoint bit flips. Two further patterns use a pair of rectangles
with the same missing vertex.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin Spin.Packed

variable {n t k l m a b c e u v w i : ℕ} {p : ℕ}

/-- Linear equations on the three orbits where a separator is needed. -/
def cut (t : ℕ) (z : ℕ → F) : F :=
  if t = 0x808890d8d9da then z 0 + z 3
  else if t = 0xc89098d1d99a then z 0 - z 1 + z 2 + z 3
  else if t = 0x889098e1e2e3 then z 0 + z 4
  else 0

def hit (p k : ℕ) : Bool := decide (k < 256) && p.testBit (9*k)

def direct (n p k : ℕ) : Bool :=
  let ok := (List.range (2^n)).filter (hit p)
  ok.any fun a => ok.any fun b =>
    (((a ^^^ k) &&& (b ^^^ k)) == 0) && hit p (a ^^^ b ^^^ k)

def twin (n p k l a b c u v w : ℕ) : Bool :=
  (decide (l < 256) && !hit p l) &&
  ((hit p a && hit p b && hit p c) && (hit p u && hit p v && hit p w)) &&
  (List.range n).all fun i =>
    decide (signAt l i = signAt a i + signAt b i - signAt c i) &&
    decide (signAt l i = signAt u i + signAt v i - signAt w i) &&
    decide (signAt k i = signAt a i + signAt c i + signAt u i + signAt w i)

def pass (n t p k : ℕ) : Bool :=
  let sep := decide (cut t (signAt k) ≠ 0)
  if hit p k then !sep
  else sep || direct n p k ||
    (twin n p k 4 5 22 23 20 1 17 || twin n p k 4 5 8 9 1 20 17)

def test (n t : ℕ) : Bool :=
  let p := Packed.eval n t axis
  !(p.score == 96) ||
    ((4 ≤ n && (t != 0x889098e1e2e3 || 5 ≤ n)) &&
      (List.range (2^n)).all (pass n t (marks p)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem certified (hn : n ≤ 6) (ht : t ∈ catalogue n) : test n t = true := by
  have check : ∀ i : Fin 7, (catalogue i.val).all (test i.val) = true := by decide +kernel
  exact List.all_eq_true.mp (check ⟨n,by omega⟩) t ht

theorem disjoint_moves (d : ((a ^^^ k) &&& (b ^^^ k)) = 0) (i : ℕ) :
    signAt k i = signAt a i + signAt b i - signAt (a ^^^ b ^^^ k) i := by
  have e := congrArg (fun x : ℕ => x.testBit i) d
  simp only [signAt,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
  revert e
  cases a.testBit i <;> cases b.testBit i <;> cases k.testBit i <;> decide

theorem direct_ok (h : direct n p k = true) :
    ∃ a b c, hit p a = true ∧ hit p b = true ∧ hit p c = true ∧
      ∀ i, signAt k i = signAt a i + signAt b i - signAt c i := by
  simp only [direct,List.any_eq_true,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,⟨_,u⟩,b,⟨_,v⟩,e,w⟩ := h
  exact ⟨a,b,_,u,v,w,disjoint_moves e⟩

theorem twin_ok (h : twin n p k l a b c u v w = true) :
    (l < 256 ∧ hit p l = false) ∧
    ((hit p a = true ∧ hit p b = true ∧ hit p c = true) ∧
      (hit p u = true ∧ hit p v = true ∧ hit p w = true)) ∧
    ∀ i, i < n →
      signAt l i = signAt a i + signAt b i - signAt c i ∧
      signAt l i = signAt u i + signAt v i - signAt w i ∧
      signAt k i = signAt a i + signAt c i + signAt u i + signAt w i := by
  simpa only [twin,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true,
    List.mem_range,and_assoc] using h

theorem test_ok (hn : n ≤ 6) (ht : t ∈ catalogue n) (eq : (Packed.eval n t axis).score = 96) :
    4 ≤ n ∧ (t = 0x889098e1e2e3 → 5 ≤ n) ∧
      ∀ k, k < 2^n → pass n t (marks (Packed.eval n t axis)) k = true := by
  have h := certified hn ht
  simp only [test,eq,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1,fun e => h.1.2.resolve_left (not_not.mpr e),h.2⟩

theorem pass_ok (h : pass n t p k = true) :
    (hit p k = true → cut t (signAt k) = 0) ∧
    (hit p k = false → cut t (signAt k) = 0 →
      direct n p k = true ∨ twin n p k 4 5 22 23 20 1 17 = true ∨
        twin n p k 4 5 8 9 1 20 17 = true) := by
  cases b : hit p k <;> simp [pass,b] at h ⊢
  · intro e
    simpa [e] using h
  exact h

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
