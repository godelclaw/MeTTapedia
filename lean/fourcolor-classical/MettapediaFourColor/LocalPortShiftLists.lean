import MettapediaFourColor.LocalPortShiftExact
import MettapediaFourColor.LocalPortTrace

/-!
# Branching on the shortest remaining colour list
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
namespace SmallLists

/-- A set bit in mask A forbids the first colour at that site, and
likewise for the other three. Prefer the least vertex that has the
fewest remaining choices. -/
def pick (live A B C D : ℕ) :=
  let no := A &&& B &&& C &&& D
  let single := live &&& (((A &&& B) &&& (C ||| D)) ||| ((C &&& D) &&& (A ||| B)))
  let pair := live &&& ((A &&& B) ||| (A &&& C) ||| (A &&& D) |||
    (B &&& C) ||| (B &&& D) ||| (C &&& D))
  let xs := if no != 0 then no else if single != 0 then single else
    if pair != 0 then pair else live
  (xs ^^^ (xs &&& (xs-1))).log2

/-- Assign one remaining colour and forbid it at every neighbour.
The cutoff bounds the depth, including the terminal contradiction. -/
def check {n : ℕ} [NeZero n] (adj : Fin n → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, live, A, B, C, D =>
    let i := Fin.ofNat n (pick live A B C D)
    let rest := live ^^^ (1 <<< i.val)
    let v := adj i
    (A.testBit i.val || check adj k rest (A ||| v) B C D) &&
    (B.testBit i.val || check adj k rest A (B ||| v) C D) &&
    (C.testBit i.val || check adj k rest A B (C ||| v) D) &&
    (D.testBit i.val || check adj k rest A B C (D ||| v))

variable {n : ℕ} {adj : Fin n → ℕ} {q : Fin n → Ink}
  {live A B C D : ℕ}

def Miss (q : Fin n → Ink) (c mask : ℕ) :=
  ∀ i, q i = tone c → mask.testBit i.val = false

theorem Miss.push {a : ℕ} (proper : ∀ i j, (adj i).testBit j.val = true → q i ≠ q j)
    (miss : Miss q a A) {i : Fin n} (hit : q i = tone a) : Miss q a (A ||| adj i) := by
  intro j eq
  have far : (adj i).testBit j.val = false :=
    Bool.eq_false_iff.mpr (fun k => proper _ _ k (hit.trans eq.symm))
  rw [Nat.testBit_or,miss j eq,far]
  rfl

/-- Only soundness is needed. The vertex choice and cutoff can be
changed freely. A colouring survives at least one branch. -/
theorem survives [NeZero n] (proper : ∀ i j, (adj i).testBit j.val = true → q i ≠ q j)
    (a : Miss q 0 A) (b : Miss q 1 B) (c : Miss q 2 C) (d : Miss q 3 D)
    (k : ℕ) : check adj k live A B C D = false := by
  induction k generalizing live A B C D with
  | zero => rfl
  | succ k ih =>
    let i := Fin.ofNat n (pick live A B C D)
    let rest := live ^^^ (1 <<< i.val)
    have tags : ∀ v : Ink, v = tone 0 ∨ v = tone 1 ∨ v = tone 2 ∨ v = tone 3 := by decide
    rw [check]
    change ((A.testBit i.val || check adj k rest (A ||| adj i) B C D) &&
      (B.testBit i.val || check adj k rest A (B ||| adj i) C D) &&
      (C.testBit i.val || check adj k rest A B (C ||| adj i) D) &&
      (D.testBit i.val || check adj k rest A B C (D ||| adj i))) = false
    rcases tags (q i) with h|h|h|h
    · simp only [a i h,
        ih (live := rest) (a.push proper h) b c d,Bool.false_or,Bool.false_and]
    · simp only [b i h,ih (live := rest) a (b.push proper h) c d,Bool.false_or,Bool.and_false,
        Bool.false_and]
    · simp only [c i h,ih (live := rest) a b (c.push proper h) d,Bool.false_or,Bool.and_false,
        Bool.false_and]
    · simp only [d i h,ih (live := rest) a b c (d.push proper h),Bool.false_or,Bool.and_false]

def mask {α : Type} (src : List α) (f : α → ℕ) : ℕ :=
  (src.map f).foldr (· ||| ·) 0

theorem find {α : Type} {src : List α} {f : α → ℕ} {i : ℕ}
    (h : (mask src f).testBit i = true) : ∃ t ∈ src, (f t).testBit i = true := by
  unfold mask at h
  induction src with
  | nil => simp at h
  | cons t l ih =>
    rw [List.map_cons,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|k
    · exact ⟨t,by simp,hit⟩
    obtain ⟨u,m,e⟩ := ih k
    exact ⟨u,List.mem_cons_of_mem _ m,e⟩

def row (edges : List (Fin n × Fin n)) (i : Fin n) :=
  mask edges fun s => if i = s.1 then 1 <<< s.2.val else if i = s.2 then 1 <<< s.1.val else 0

def forbidden (old : List (Fin n × ℕ)) (a : ℕ) :=
  mask old fun s => if s.2 = a then 1 <<< s.1.val else 0

private theorem spot {i j : Fin n} (e : Nat.testBit (1 <<< i.val) j.val = true) : i = j := by
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow] at e
  exact Fin.ext (decide_eq_true_iff.mp e)

theorem respect {edges : List (Fin n × Fin n)}
    (ok : ∀ s ∈ edges, q s.1 ≠ q s.2) (i j : Fin n)
    (h : (row edges i).testBit j.val = true) : q i ≠ q j := by
  obtain ⟨s,m,k⟩ := find h
  split at k
  · subst i
    rw [← spot k]
    exact ok s m
  split at k
  · subst i
    rw [← spot k]
    exact (ok s m).symm
  simp at k

theorem omit_old {old : List (Fin n × ℕ)}
    (no : ∀ s ∈ old, q s.1 ≠ tone s.2) (a : ℕ) : Miss q a (forbidden old a) := by
  intro i eq
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,m,k⟩ := find h
  split at k
  · rename_i e
    apply no s m
    rw [e,spot k]
    exact eq
  simp at k

end SmallLists

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
