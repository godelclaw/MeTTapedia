import MettapediaFourColor.LocalPortRibbonPath

/-!
# Comparing two failed colourings of the same path

Swap 2 and 3 on only the far side of a cut. If both lists force
the same final colour 2, read the forced paths backwards. All
the forbidden colours beyond the cut must be 1. Thus both paths
alternate 2 and 3 there, with parity fixed by the endpoint.

From the near end exchange 1 and 3 before the first occurrence
of 2. That prefix rejoins the path exactly. For an even path the
changed prefix cannot reach the far side.
-/
namespace FourColor.Augment.Local.Port.Wheel.Ribbon
open Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} {a x y : ℕ → Ink} {u v : Ink}
attribute [local instance] Classical.propDecidable

def swap (t : Ink) := if t = ink 2 then ink 3 else if t = ink 3 then ink 2 else t

def far (i : ℕ) := if i % 2 = 0 then ink 2 else ink 3
def near (i : ℕ) := if i % 2 = 0 then ink 3 else ink 1

variable {b : ℕ → Ink}

theorem suffix (p : Forced n a x) (q : Forced n b y)
    (last : x n = ink 2) (endpt : y n = ink 2)
    (i : ℕ) (hi : i ≤ n) (tail : ∀ l, i ≤ l → l < n → b l = swap (a l)) :
    x i = far (n-i) ∧ y i = far (n-i) ∧ ∀ l, i ≤ l → l < n → a l = ink 1 := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨by simp [far,last],by simp [far,endpt],fun _ _ _ => by omega⟩
  | of_succ j hj ih =>
    obtain ⟨left,right,ones⟩ := ih (fun l h => tail l (by omega))
    rw [p.law j hj] at left
    rw [q.law j hj,tail j le_rfl hj] at right
    have read : ∀ z l r c : Ink, (z = ink 2 ∨ z = ink 3) → l ≠ 0 → r ≠ 0 →
        l + c = z → r + swap c = z → c ≠ 0 → l = z + ink 1 ∧ r = z + ink 1 ∧ c = ink 1 := by
      decide +kernel
    have active : a j ≠ 0 := by
      intro zero
      apply p.next j hj
      rw [p.law j hj,zero,add_zero]
    have change : far (n-(j+1)) + ink 1 = far (n-j) := by
      unfold far
      split <;> split <;> first | omega | decide +kernel
    obtain ⟨le,ri,c⟩ := read (far (n-(j+1))) _ _ _ (by unfold far; split <;> simp)
      (p.live j (by omega)) (q.live j (by omega)) left right active
    refine ⟨le.trans change,ri.trans change,?_⟩
    intro l lo hi
    rcases lo.eq_or_lt with rfl|lt
    · exact c
    exact ones l lt hi

theorem back (p : Forced n a x) (q : Forced n b y) (even : n % 2 = 0)
    (last : x n = ink 2) (endpt : y n = ink 2)
    (i : ℕ) (hi : i ≤ n) (tail : ∀ l, i ≤ l → l < n → b l = swap (a l)) :
    x i = far i ∧ y i = far i := by
  obtain ⟨left,right,_⟩ := suffix p q last endpt i hi tail
  have eq : far (n-i) = far i := by unfold far; rw [show (n-i)%2 = i%2 by omega]
  exact ⟨left.trans eq,right.trans eq⟩

def adjust (x : ℕ → Ink) (i : ℕ) :=
  if ∃ m ≤ i, x m = ink 2 then x i else x i + ink 2

theorem front (p : Forced n a x) (start : x 0 = ink 3)
    {i : ℕ} (hi : i ≤ n) (no : ¬∃ m ≤ i, x m = ink 2) : x i = near i := by
  induction i with
  | zero => exact start
  | succ i ih =>
    have prev := ih (by omega) (fun ⟨m,h,e⟩ => no ⟨m,by omega,e⟩)
    have ne := p.next i hi
    rw [prev] at ne
    have side : x (i+1) ≠ ink 2 := fun e => no ⟨_,le_rfl,e⟩
    have next : ∀ t : Ink, t ≠ 0 → t ≠ ink 2 → near i ≠ t → t = near (i+1) := by
      unfold near
      split <;> split <;> first | omega | decide +kernel
    exact next _ (p.live _ hi) side ne

theorem rejoin (p : Forced n a x) (start : x 0 = ink 3)
    {i : ℕ} (hi : i ≤ n) (tail : x i = far i) : adjust x i = x i ∧ x i ≠ ink 1 := by
  have hit : ∃ m ≤ i, x m = ink 2 := by
    by_contra miss
    have eq := (front p start hi miss).symm.trans tail
    have diff : near i ≠ far i := by
      unfold near far
      split <;> decide +kernel
    exact diff eq
  refine ⟨ite_eq_left hit,?_⟩
  rw [tail]
  unfold far
  split <;> decide +kernel

/-- The only possible obstruction to splicing the two paths is an
even run of twos followed by an odd run of ones. -/
def SingleBreak (n : ℕ) (a : ℕ → Ink) : Prop :=
  n % 2 = 1 ∧ ∃ i ≤ n, i % 2 = 0 ∧
    ∀ l < n, a l = if l < i then ink 2 else ink 1

theorem splice (p : Forced n a x) (q : Forced n b y) (start : x 0 = ink 3)
    (last : x n = ink 2) (endpt : y n = ink 2) (regular : ¬ SingleBreak n a)
    (i : ℕ) (hi : i ≤ n) (tail : ∀ l, i ≤ l → l < n → b l = swap (a l)) :
    adjust x i = x i ∧ x i ≠ ink 1 := by
  by_cases even : n % 2 = 0
  · exact rejoin p start hi (back p q even last endpt i hi tail).1
  obtain ⟨eq,_,ones⟩ := suffix p q last endpt i hi tail
  have far_ne : x i ≠ ink 1 := by rw [eq]; unfold far; split <;> decide +kernel
  refine ⟨?_,far_ne⟩
  suffices hit : ∃ m ≤ i, x m = ink 2 from ite_eq_left hit
  by_contra miss
  have prefix_at (l) (hl : l ≤ i) : x l = near l :=
    front p start (hl.trans hi) fun ⟨m,hm,e⟩ => miss ⟨m,hm.trans hl,e⟩
  apply regular
  refine ⟨by omega,i,hi,?_,?_⟩
  · by_contra h
    exact far_ne ((prefix_at i le_rfl).trans (ite_eq_right h))
  intro l hl
  split
  next lt =>
    have step := p.law l hl
    rw [prefix_at _ lt,prefix_at _ lt.le] at step
    have force : ∀ c : Ink, near (l+1) = near l + c → c = ink 2 := by
      unfold near
      split <;> split <;> first | omega | decide +kernel
    exact force _ step
  next ge => exact ones l (by omega) hl

theorem adjusted (p : Forced n a x) : Run n a (adjust x) := by
  have live (i) (hi : i ≤ n) : adjust x i ≠ 0 := by
    unfold adjust
    split
    · exact p.live i hi
    next h =>
      exact (show ∀ t : Ink, t ≠ ink 2 → t + ink 2 ≠ 0 by decide +kernel)
        _ (fun e => h ⟨i,le_rfl,e⟩)
  have link (i) (hi : i < n) :
      adjust x i ≠ adjust x (i+1) ∧ adjust x (i+1) ≠ a i := by
    by_cases h : ∃ m ≤ i, x m = ink 2
    · have h' : ∃ m ≤ i+1, x m = ink 2 := by
        obtain ⟨m,h,e⟩ := h
        exact ⟨m,by omega,e⟩
      simp only [adjust,ite_eq_left h,ite_eq_left h']
      exact ⟨p.next i hi,p.clear i hi⟩
    have miss : x i ≠ ink 2 := fun e => h ⟨_,le_rfl,e⟩
    have eq : (∃ m ≤ i+1, x m = ink 2) ↔ x (i+1) = ink 2 := by
      refine ⟨fun ⟨m,hm,e⟩ => ?_,fun e => ⟨_,le_rfl,e⟩⟩
      have : m = i+1 := by by_contra bad; exact h ⟨m,by omega,e⟩
      rwa [← this]
    simp only [adjust,ite_eq_right h,eq]
    exact (show ∀ s t c : Ink, s ≠ ink 2 → s ≠ 0 → t ≠ 0 → s ≠ t → t = s+c →
      let u := if t = ink 2 then t else t + ink 2
      s + ink 2 ≠ u ∧ u ≠ c by decide +kernel)
      _ _ _ miss (p.live i (by omega)) (p.live (i+1) hi) (p.next i hi) (p.law i hi)
  exact ⟨live,fun i h => (link i h).1,fun i h => (link i h).2⟩

end
end FourColor.Augment.Local.Port.Wheel.Ribbon
