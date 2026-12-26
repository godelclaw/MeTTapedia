import Mettapedia.Combinatorics.WitnessRigidity.PeelTable

/-!
# Shared certificates for parallel peeling

The data specifies rival rows for each test at a row. A surviving
bit certifies that the row still has company in every incident column.
Only this implication is needed. A table may omit rivals or impose
additional tests without making a false upper bound pass.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable
open Priced Finset

def allBits (s : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | i+1 => allBits s start i &&& s i

theorem allBits_iff (s : ℕ → ℕ) (a start n : ℕ) :
    (allBits s start n).testBit a = true ↔
      start.testBit a = true ∧ ∀ i < n, (s i).testBit a = true := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    rw [allBits, Nat.testBit_and, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_assoc]

variable {n : ℕ} {X : Type*}

def Reads (s : ℕ → ℕ) (a : ℕ) (t : Finset (Fin n)) :=
  ∀ i : Fin n, (s i.val).testBit a = true ↔ i ∈ t

theorem Reads.card {s : ℕ → ℕ} {a : ℕ} {t : Finset (Fin n)} (h : Reads s a t) :
    tally s a n = t.card := by
  have eq : ((range n).filter fun i => (s i).testBit a) = t.image Fin.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨le, e⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨⟨i, mem_range.mp le⟩, (h _).mp e, rfl⟩
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt, (h _).mpr hj⟩
  rw [tally, eq, card_image_of_injective t Fin.val_injective]

structure Scheme (n : ℕ) where
  ports : ℕ
  width : ℕ
  rival : ℕ → ℕ → ℕ → Fin n

namespace Scheme

variable (D : Scheme n)

def Sound (R : Fin n → X → Prop) : Prop :=
  ∀ i x, R i x → ∃ p : Fin D.ports, ∀ j : Fin D.width,
    D.rival i.val p.val j.val ≠ i ∧ R (D.rival i.val p.val j.val) x

def next (s : ℕ → ℕ) : ℕ → ℕ :=
  tab n fun i => allBits (fun p => anyRow (fun j => s (D.rival i p j).val) D.width)
    (s i) D.ports

def rounds (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => tab n s
  | k+1 => D.next (rounds s k)

/-- Bits set here would contradict the proposed upper bound.
At a given bit position, "one" must have that bit set. -/
def violation (s : ℕ → ℕ) (one k q : ℕ) : ℕ :=
  many (n+1) s one n q &&& (one ^^^ anyRow (D.rounds s k) n)

def check (s : ℕ → ℕ) (one : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, q) :: tail => D.violation s one k q ||| check s one tail

variable {D} {R : Fin n → X → Prop} {s : ℕ → ℕ} {a : ℕ} {t : Finset (Fin n)}
    {one k q : ℕ} {targets : List (ℕ × ℕ)}

theorem Sound.step (h : D.Sound R) (sub : ∀ i : Fin n, (s i.val).testBit a = true → i ∈ t)
    (i : Fin n) (yes : (D.next s i.val).testBit a = true) : i ∈ Priced.step R t := by
  rw [next, tab_eq _ i.isLt, allBits_iff] at yes
  apply mem_step.mpr
  refine ⟨sub i yes.1, ?_⟩
  rintro ⟨x, hit, priv⟩
  obtain ⟨p, correct⟩ := h i x hit
  obtain ⟨j, hj, val⟩ := (anyRow_iff _ _ _).mp (yes.2 _ p.isLt)
  obtain ⟨ne, other⟩ := correct ⟨j, hj⟩
  exact ne (priv _ (sub _ val) other)

theorem Sound.rounds (h : D.Sound R) (read : Reads s a t) (k : ℕ) (i : Fin n)
    (yes : (D.rounds s k i.val).testBit a = true) : i ∈ peel R k t := by
  induction k generalizing i with
  | zero =>
    rw [Scheme.rounds, tab_eq _ i.isLt] at yes
    exact (read i).mp yes
  | succ k ih =>
    rw [Scheme.rounds] at yes
    rw [peel_add]
    exact h.step ih _ yes

theorem clear {x y : ℕ} (h : x ||| y = 0) : x = 0 ∧ y = 0 := by
  have e (i : ℕ) : x.testBit i = false ∧ y.testBit i = false := by
    simpa [Nat.testBit_or] using congrArg (fun z : ℕ => z.testBit i) h
  exact ⟨Nat.eq_of_testBit_eq fun i => by simpa using (e i).1,
         Nat.eq_of_testBit_eq fun i => by simpa using (e i).2⟩

theorem check_zero (checked : D.check s one targets = 0) (target : (k,q) ∈ targets) :
    D.violation s one k q = 0 := by
  induction targets with
  | nil => simp at target
  | cons v tail ih =>
    rcases v with ⟨i,j⟩
    rw [check] at checked
    replace checked := clear checked
    rw [List.mem_cons] at target
    rcases target with h | h
    · cases h; exact checked.1
    · exact ih checked.2 h

theorem Sound.bound (h : D.Sound R) (read : Reads s a t) (bit : one.testBit a = true)
    (checked : D.check s one targets = 0) (target : (k,q) ∈ targets)
    (empty : peel R k t = ∅) : t.card < q := by
  by_contra! hq
  have hqn : q < n+1 := Nat.lt_succ_of_le (hq.trans (by
    simpa using card_le_univ t))
  have large := (many_iff s bit hqn n).mpr (read.card.symm ▸ hq)
  have none : (anyRow (D.rounds s k) n).testBit a = false := by
    by_contra! e
    obtain ⟨i, hi, he⟩ := (anyRow_iff _ _ _).mp (by simpa using e :
      (anyRow (D.rounds s k) n).testBit a = true)
    have mem := h.rounds read k ⟨i, hi⟩ he
    rw [empty] at mem
    exact notMem_empty _ mem
  have eq := congrArg (fun z : ℕ => z.testBit a) (check_zero checked target)
  simp [violation, Nat.testBit_and, Nat.testBit_xor, bit, large, none] at eq

end Scheme
end Mettapedia.Combinatorics.WitnessRigidity.PeelTable
