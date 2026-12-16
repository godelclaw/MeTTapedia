import Mettapedia.Combinatorics.WitnessRigidity.SpinBase

/-!
# Equations cutting out the small supports

Each pair gives two quadratics whose common zero set is the support
of the indicated form. Only the six-sign conference matrix uses the
second equation. The kernel checks the identity simultaneously on all
patterns. Every slot allows an arbitrary affine substitution.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}
variable {c m : ℕ} {book : List ℕ}
variable {η : Type*} [Fintype η] [DecidableEq η]

def conference : ℕ := 0xc8d098e0e89199e1a9dae2eae3abac

def complementary : ℕ → ℕ × ℕ
  | 0x8088d0d1 => (0xc09091, 0)
  | 0x8890d9da => (0xc8999a, 0)
  | 0x808890d8d9da => (0x809091d9, 0)
  | 0xc89098d1d99a => (0xc0d091da, 0)
  | 0x889098e1e2e3 => (0xa0d1d9da, 0)
  | 0x80889098e0e1e2e3 => (0x80c8d0d8a0d1d9da, 0)
  | 0x8898d9daa2e3 => (0x889899e19ae2e3, 0)
  | 0x8088d098e0d9dae2e3 => (0xc8d0e099dae2e3, 0)
  | 0x8088e0d9daa2 => (0x8088d8a0d99ae2, 0)
  | 0xc08890d8e091d9e1dae2a3 => (0xc0d0d19aa2, 0)
  | 0x889098a0e9eaebec => (0x80a8d1d9e1dae2e3, 0)
  | 0x80889098a0e8e9eaebec => (0xc0c8d0d8e0a8d1d9e1dae2e3, 0)
  | 0x8890e9e2e3ab => (0x8890e1a9e2a3eb, 0)
  | 0x8090989199e1e9e2eae3ebac => (0x809098d1d9a1a99aa2aaa3abec, 0)
  | 0x889098e89199a1e2eae3ebec => (0xc8d0d8a8a1a9dae2e3ec, 0)
  | 0x98e091a9eae3 => (0xc0d8a091a9eaa3, 0)
  | 0xc8d098e0e89199e1a9dae2eae3abac => (0xc8d0e09199eae3abac, 0x8890d8d9e9a2aaa3ec)
  | 0x8088d098a0e8d199a1e9dae2aaa3ebec => (0x809899daa3eb, 0)
  | _ => (0,0)

def marks (p : Mask) : ℕ := p.pos ||| p.neg

def pairTest (n t : ℕ) : Bool :=
  let ab := complementary t
  ((marks (eval n ab.1 axis) ||| marks (eval n ab.2 axis)) ==
    (full ^^^ marks (eval n t axis))) &&
  (ab.2 == 0 || (n == 6 && t == conference))

theorem pair_test (lo : 0 < n) (le : n ≤ 6) (ht : t ∈ catalogue n) :
    pairTest n t = true := by
  have h : ∀ i : Fin 7, i.val > 0 →
      (catalogue i.val).all (pairTest i.val) = true := by decide +kernel
  exact List.all_eq_true.mp (h ⟨n,by omega⟩ lo) t ht

theorem At.marks (h : At p k e) : (marks p).testBit (9*k) = decide (e ≠ 0) := by
  rw [Packed.marks,Nat.testBit_or,h.1,h.2]
  clear h
  revert e
  decide

theorem full_bit (hk : k < 2^8) : full.testBit (9*k) = true := by
  have h : ∀ i : Fin 256, full.testBit (9*i.val) = true := by decide +kernel
  exact h ⟨k,hk⟩

theorem complement (h : pairTest n t = true) (le : n ≤ 8) (v : Frame ι) (x : Finset ι) :
    eval n t (v.val x) ≠ 0 ↔
      eval n (complementary t).1 (v.val x) = 0 ∧ eval n (complementary t).2 (v.val x) = 0 := by
  obtain ⟨k,hk,hx⟩ := realize v x 8
  have b (c) : (marks (eval n c axis)).testBit (9*k) = decide (eval n c (v.val x) ≠ 0) :=
    (eval_axis v le_rfl le c x k hk (hx.mono le)).marks
  have e := congrArg (fun z : ℕ => z.testBit (9*k)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
  simp only [Nat.testBit_or,Nat.testBit_xor,full_bit hk,b] at e
  simp only [ne_eq]
  by_cases hn : eval n t (v.val x) = 0 <;> simp [hn] at e ⊢ <;> tauto

theorem single_or_rare (h : pairTest n t = true) :
    (complementary t).2 = 0 ∨ n = 6 ∧ t = conference := by
  simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp h).2

theorem signed_cost {g : Finset η → F} (h : Cost g 2) (c : ℕ) :
    Cost (fun x => signedTerm c (g x)) 2 := by
  unfold signedTerm
  by_cases he : c%2 = 0
  · simpa [he] using h
  simpa [he] using ((Cost.constant (ι := η) (0:F)).mono (by decide : 0 ≤ 2)).sub h

theorem poly_cost {z : Finset η → ℕ → F} (h : ∀ i, Cost (fun x => z x i) 1) (r t : ℕ) :
    Cost (fun x => poly (z x) r t) 2 := by
  induction r generalizing t with
  | zero => exact (Cost.constant _).mono (by decide)
  | succ r ih =>
    by_cases hz : t = 0
    · simp only [poly,hz,ite_true]
      exact (Cost.constant _).mono (by decide)
    simp only [poly,hz,ite_false]
    exact (signed_cost ((h _).mul (h _)) _).add (ih _)

theorem eval_cost {z : Finset η → ℕ → F} (h : ∀ i, i < n → Cost (fun x => z x i) 1) (t : ℕ) :
    Cost (fun x => eval n t (z x)) 2 := by
  apply poly_cost
  intro i
  by_cases hi : i < n
  · simp only [hi,ite_true]
    exact h i hi
  simp only [hi,ite_false]
  exact (Cost.constant _).mono (by decide)

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
