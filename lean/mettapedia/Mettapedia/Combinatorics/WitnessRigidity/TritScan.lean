import Mettapedia.Combinatorics.WitnessRigidity.TritOrbit

/-!
# Scanning all linear extensions of a contraction

A search of depth r covers all 3^r coefficient vectors by adding
one ternary multiple at a time. Heavy children consume no data.
A light child consumes a checked hint. The zero state is absorbing,
so a nonzero final state certifies every branch, regardless of how
the hints were produced.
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

def visit (n : ℕ) (book : List ℕ) (p : Mask) (c : ℕ) : ℕ :=
  if 96 < p.score then c
  else if test n book p c then c >>> (if c % 16 < 8 then 4 else 37)
  else 0

def step (n b j : ℕ) : Mask := ((axis n).plus (axis b).opposite).times (axis j)

def scan (n b : ℕ) (book : List ℕ) : ℕ → Mask → ℕ → ℕ
  | 0, p, c => visit (n+1) book p c
  | r+1, p, c =>
    let s := step n b r
    let d := scan n b book r p c
    let e := scan n b book r (p.plus s) d
    scan n b book r (p.plus s.opposite) e

theorem visit_zero (n : ℕ) (book : List ℕ) (p : Mask) : visit n book p 0 = 0 := by
  unfold visit
  split_ifs <;> rfl

theorem scan_zero (n b : ℕ) (book : List ℕ) (r : ℕ) (p : Mask) :
    scan n b book r p 0 = 0 := by
  induction r generalizing p with
  | zero => exact visit_zero _ _ _
  | succ r ih => simp only [scan,ih]

theorem scan_prev (h : scan n b book r p c ≠ 0) : c ≠ 0 := by
  intro he
  rw [he,scan_zero] at h
  contradiction

def stepValue (v : Frame ι) (n b j : ℕ) (x : Finset ι) :=
  (v.val x n - v.val x b) * v.val x j

theorem step_reads (v : Frame ι) (hn : n < 8) (hb : b < n) (ha : a < n) :
    Reads v (n+1) (step n b a) (stepValue v n b a) := by
  intro x k hk hx
  unfold stepValue
  rw [← hx _ (Nat.lt_succ_self n),← hx _ (hb.trans (Nat.lt_succ_self n)),
      ← hx _ (ha.trans (Nat.lt_succ_self n)),sub_eq_add_neg]
  exact ((axis_at hn hk).plus (axis_at (hb.trans hn) hk).opposite).times (axis_at (ha.trans hn) hk)

theorem Reads.plus (a : Reads v n p f) (b : Reads v n q g) :
    Reads v n (p.plus q) (fun x => f x + g x) :=
  fun x k hk hx => (a x k hk hx).plus (b x k hk hx)

theorem Reads.opposite (a : Reads v n p f) : Reads v n p.opposite (fun x => -f x) :=
  fun x k hk hx => (a x k hk hx).opposite

theorem scan_sound (h : scan n b book r p c ≠ 0) (hn : n < 8) (hb : b < n)
    (hr : r ≤ n) (rd : Reads v (n+1) p f) (w : ℕ → F) :
    ∃ z, Reads v (n+1) z (fun x => f x + ∑ j ∈ range r, stepValue v n b j x * w j) ∧
      (96 < z.score ∨ ∃ t, test (n+1) book z t = true) := by
  induction r generalizing p c f with
  | zero =>
    refine ⟨p,by simpa using rd,?_⟩
    rw [scan,visit] at h
    split at h
    · exact Or.inl ‹_›
    split at h
    · exact Or.inr ⟨c,‹_›⟩
    contradiction
  | succ r ih =>
    rw [scan] at h
    have e : ∃ z d, scan n b book r z d ≠ 0 ∧ Reads v (n+1) z
        (fun x => f x + stepValue v n b r x * w r) := by
      have s := step_reads v hn hb (show r < n by omega)
      rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 by decide) (w r) with u|u|u
      · exact ⟨_,_,scan_prev (scan_prev h),by simpa [u] using rd⟩
      · exact ⟨_,_,scan_prev h,by simpa [u] using rd.plus s⟩
      exact ⟨_,_,h,by simpa [u] using rd.plus s.opposite⟩
    obtain ⟨z,d,hs,hh⟩ := e
    simpa only [sum_range_succ,← add_assoc,add_right_comm (f _)] using
      ih hs (by omega) hh

def checkRow (n b m t : ℕ) (book : List ℕ) (c : ℕ) : Bool :=
  scan n b book n (eval m t axis) c != 0

variable [Fintype ι]

theorem Reads.light_score (h : Reads v n p (fun x => e * f x)) (d : Distinct v n)
    (le : n ≤ 8) (he : e ≠ 0) (lf : Light f) : p.score ≤ 96 := by
  have eq := h.weight d le
  have w : WitnessRigidity.weight (fun x => e * f x) = WitnessRigidity.weight f := by
    simp [WitnessRigidity.weight,he]
  rw [w] at eq
  unfold Light at lf
  have pos := Nat.two_pow_pos (Fintype.card ι)
  apply le_of_mul_le_mul_right _ pos
  omega

theorem checkRow_sound (h : checkRow n b m t book c = true)
    (hn : n < 8) (hb : b < n) (hm : m ≤ n) (he : e ≠ 0)
    (q : Quadratic f A) (d : Distinct v (n+1)) (hs : slots v (n+1) = vertices A)
    (lf : Light f) (w : ℕ → F)
    (eq : ∀ x, eval m t (v.val x) + ∑ j ∈ range n, stepValue v n b j x * w j = e * f x) :
    Listed (n+1) book f := by
  have le : n+1 ≤ 8 := hn
  have rd := eval_axis v (hm.trans (Nat.le_succ n)) le t
  obtain ⟨z,hz,hcheck⟩ := scan_sound (bne_iff_ne.mp h) hn hb le_rfl rd w
  rw [funext eq] at hz
  obtain ⟨u,ht⟩ := hcheck.resolve_left (not_lt.mpr (hz.light_score d le he lf))
  exact test_sound ht hz le he q d hs

def Rows (n m t : ℕ) (book : List ℕ) : Prop :=
  ∀ b, b < n → ∃ c, checkRow n b m t book c = true

def Level (lists : ℕ → List ℕ) (n : ℕ) : Prop :=
  ∀ m, m ≤ n → (m ≠ 0 ∨ n ≤ 2) → ∀ t ∈ lists m, Rows n m t (lists (n+1))

def verifyRows (n m t : ℕ) (book hints : List ℕ) : Bool :=
  (List.range n).all fun b => checkRow n b m t book (hints[b]?.getD 0)

theorem rows_of_checks (hints : List ℕ) (h : verifyRows n m t book hints = true) :
    Rows n m t book := by
  intro b hb
  exact ⟨_,List.all_eq_true.mp h b (List.mem_range.mpr hb)⟩

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
