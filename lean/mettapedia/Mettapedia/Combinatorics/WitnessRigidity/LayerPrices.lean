import Mettapedia.Combinatorics.WitnessRigidity.RestrictionCost

/-!
# The cost of attaining the block bound on a Hamming layer

A is the sum of the two worst minimum live costs. U b includes the
constant b in the maxima. At a branching gate the potential n + 2U
for the neutral bit is superadditive. If the absorber is possible,
one child can supply both constants, which pays for the loss in A.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b p : Bool}

structure Balance (D : Diagram) : Prop where
  bound : ∀ b, D.Forced b → 5*D.c ≤ D.n + 2*D.U b
  mixed : ∀ b, D.Forced b → 5*D.c ≤ D.n + D.U b + D.A + 1
  strict : ∀ b, D.Forced b → D.Forced (!b) → D.A < D.U b → 5*D.c + 1 ≤ D.n + D.U b + D.A
  large : 2 ≤ D.c → 5*D.c ≤ D.n + 2*D.A + 2
  small : D.c = 1 → ∀ b, D.Forced b → 2 ≤ D.n + D.A

theorem Balance.rich (h : 5*D.c ≤ D.n + 2*D.A) : D.Balance := by
  constructor
  · intro b _; have := D.live_le b; omega
  · intro b _; have := D.live_le b; omega
  · intro b _ _ _; omega
  · omega
  · intro _ _ _; omega

theorem Balance.single (t : Formula D) (h : D.Active) (c : D.c = 1)
    (u : ∀ b, D.Forced b → 2 ≤ D.n + D.A) (v : ∀ b, D.Forced b → D.Forced (!b) →
      4 ≤ D.n + D.A) : D.Balance := by
  have two (b) (e : D.Forced b) : 2 ≤ D.U b :=
    Nat.add_le_add (budget_pos t h (by omega) e false) (budget_pos t h (by omega) e true)
  constructor
  · intro b e
    have := two b e
    obtain ⟨i⟩ := t.positive.mpr (by omega)
    obtain ⟨w,hw⟩ := h i
    obtain ⟨v,hv⟩ := e
    have := t.cost_sum w
    have := t.cost_sum v
    by_contra! hlt
    rw [t.zero_unique (w := w) (v := v) true (by omega) (by omega),hv] at hw
    contradiction
  · intro b e
    have := two b e
    have := u b e
    omega
  · intro b e k _
    have := two b e
    have := v b e k
    omega
  · omega
  · exact fun _ => u

theorem Balance.guard (t : Formula D) (h : D.Active) (c : D.c = E.c)
    (d : 0 < E.c) (k : E.Balance) (u : E.n + E.A + 2 ≤ D.n + D.A)
    (v : E.n ≤ D.n) (w : E.A ≤ D.A) (m : ∀ b, D.Forced b → D.Forced (!b) →
      ∃ s, E.Forced s) : D.Balance := by
  by_cases e : E.c = 1
  · apply single t h (c.trans e) (fun _ _ => by omega)
    intro b hb hnb
    obtain ⟨s,hs⟩ := m b hb hnb
    have := k.small e s hs
    omega
  have := k.large (by omega)
  apply rich
  omega

theorem Balance.branch (h : (node a D E).Active) (d : Nonempty D.Live)
    (e : Nonempty E.Live) (x : D.Balance) (y : E.Balance) : (node a D E).Balance := by
  obtain ⟨hx,hy,hz⟩ := h.branch d e
  have i := h.left_forced e
  have j := h.right_forced d
  have xi := x.bound _ i
  have yi := y.bound _ j
  have xm := x.mixed _ i
  have ym := y.mixed _ j
  have nc : (node a D E).c = D.c + E.c := rfl
  have nn : (node a D E).n = D.n + E.n := rfl
  have nd := D.live_le (!a)
  have ne := E.live_le (!a)
  by_cases hit : (node a D E).Forced a
  · apply rich
    rcases hit.absorber with l|r
    · by_cases s : D.A < D.U (!a)
      · have := x.strict _ i (by simpa using l) s
        omega
      omega
    · by_cases s : E.A < E.U (!a)
      · have := y.strict _ j (by simpa using r) s
        omega
      omega
  have only (b) (hb : (node a D E).Forced b) : b = !a := by
    cases a <;> cases b <;> first | rfl | contradiction
  constructor
  · intro b hb
    rw [only b hb]
    omega
  · intro b hb
    rw [only b hb]
    omega
  · intro b hb hk
    have := only b hb
    have := only _ hk
    cases a <;> cases b <;> contradiction
  · omega
  · omega

theorem balance (t : Formula D) (h : D.Active) (c : 0 < D.c) : D.Balance := by
  induction t with
  | outer => exact False.elim (Nat.lt_irrefl 0 c)
  | inner s =>
    have none (b) (hb : (inner s).Forced b) : False := by
      obtain ⟨w,e⟩ := hb
      simp [inner] at e
    exact Balance.single (.inner s) h rfl (fun b hb => (none b hb).elim)
      (fun b hb => (none b hb).elim)
  | @node a D E t u ih ik =>
    change 0 < D.c + E.c at c
    rcases Nat.eq_zero_or_pos D.c with d|d
    · have e : 0 < E.c := by omega
      have g := h.guard_left (u.positive.mpr e) t d
      have x := h.only_right (u.positive.mpr e) false
      have y := h.only_right (u.positive.mpr e) true
      apply Balance.guard (.node a t u) h (by change D.c + E.c = E.c; omega)
        e (ik h.right e)
      · change E.n + E.A + 2 ≤ D.n + E.n + _
        omega
      · exact Nat.le_add_left _ _
      · unfold A
        omega
      · intro b hb hnb
        have hn : (node a D E).Forced (!a) := by
          cases a <;> cases b <;> first | exact hb | exact hnb
        exact ⟨_,hn.neutral.2⟩
    rcases Nat.eq_zero_or_pos E.c with e|e
    · have g := h.guard_right (t.positive.mpr d) u e
      have x := h.only_left (t.positive.mpr d) false
      have y := h.only_left (t.positive.mpr d) true
      apply Balance.guard (.node a t u) h (by change D.c + E.c = D.c; omega)
        d (ih h.left d)
      · change D.n + D.A + 2 ≤ D.n + E.n + _
        omega
      · exact Nat.le_add_right _ _
      · unfold A
        omega
      · intro b hb hnb
        have hn : (node a D E).Forced (!a) := by
          cases a <;> cases b <;> first | exact hb | exact hnb
        exact ⟨_,hn.neutral.1⟩
    exact Balance.branch h (t.positive.mpr d) (u.positive.mpr e)
      (ih h.left d) (ik h.right e)

/-- Width is the largest permitted difference of Hamming weights. -/
def band (D : Diagram) (k w : ℕ) : Finset D.Out :=
  univ.filter fun v => k ≤ D.bits true v ∧ D.bits true v ≤ k+w

def Covers (D : Diagram) (k w : ℕ) : Prop :=
  ∀ r, ∃ v, D.cut v = r ∧ k ≤ D.bits true v ∧ D.bits true v ≤ k+w

theorem covers_iff (t : Formula D) (k w : ℕ) :
    D.Covers k w ↔ D.count (D.band k w) = 2 ^ D.c + 1 := by
  rw [t.full_iff]
  simp [Covers,band,and_comm]

variable {k w : ℕ}

theorem Covers.cost (h : D.Covers k w) (t : Formula D) (b : Bool) :
    D.U b ≤ D.n + w := by
  have limits (r) : k + D.price false r ≤ D.n ∧ D.price true r ≤ k + w := by
    obtain ⟨v,e,q⟩ := h r
    have := price_le false e
    have := price_le true e
    have := t.cost_sum v
    omega
  have x : k + D.live false ≤ D.n := by
    have n : k ≤ D.n := by have := limits (.inl b); omega
    have hl : D.live false ≤ D.n - k := Finset.sup_le fun i _ => by
      have := limits (.inr i)
      omega
    omega
  have y : D.live true ≤ k + w := Finset.sup_le fun i _ => (limits (.inr i)).2
  have := limits (.inl b)
  unfold U budget
  omega

theorem Covers.lower (h : D.Covers k w) (t : Formula D) : 5*D.c ≤ 3*D.n + 2*w := by
  have hits (r) : D.Hits r := by
    obtain ⟨v,e,_⟩ := h r
    exact ⟨v,e⟩
  rcases Nat.eq_zero_or_pos D.c with d|d
  · omega
  have := (balance t (fun i => hits _) d).bound false (hits _)
  have := h.cost t false
  omega

theorem env_card (t : Formula D) : Fintype.card D.Out = 2^D.n := by
  induction t with
  | inner s => change Fintype.card Unit = 2^0; simp
  | outer s => change Fintype.card Bool = 2^1; simp
  | @node a D E _ _ ih ik =>
    change Fintype.card (D.Out × E.Out) = 2 ^ (D.n + E.n)
    rw [Fintype.card_prod,ih,ik,pow_add]

theorem Covers.information (h : D.Covers k w) (t : Formula D) : D.c + 1 ≤ D.n := by
  have q : 2^D.c + 1 ≤ 2^D.n := by
    rw [← env_card t, ← (covers_iff t k w).mp h]
    classical
    rw [t.count_eq]
    exact card_image_le.trans (card_le_univ _)
  by_contra! e
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show D.n ≤ D.c by omega)
  omega

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
