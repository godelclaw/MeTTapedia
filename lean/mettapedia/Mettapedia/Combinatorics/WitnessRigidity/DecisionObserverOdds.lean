import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverBinary

/-!
# Two individually constant decisions can require every history jointly
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

def wager (r : X → ℝ) (i : Bool) (x : X) (a : Bool) : ℝ :=
  if a then (if i then 1 else -r x) else 0

variable {r : X → ℝ} {K : X → Y → ℝ}

omit [Fintype X] in
theorem odds_iff (hr : ∀ x, 0 < r x) (x z : X) :
    Compatible (diff (wager r) x) (diff (wager r) z) ↔ r x = r z := by
  constructor
  · rintro (he|he|⟨ha,_⟩|⟨ha,_⟩|⟨c,_,he⟩)
    · have hh := congrFun he true
      simp [diff,wager] at hh
    · have hh := congrFun he true
      simp [diff,wager] at hh
    · have hh := ha false
      simp [diff,wager] at hh
      exact ((hr x).not_ge hh).elim
    · have hh := ha true
      norm_num [diff,wager] at hh
    have hc := congrFun he true
    simp [diff,wager] at hc
    have hh := congrFun he false
    simpa [diff,wager,← hc] using hh.symm
  intro he
  right; right; right; right
  exact ⟨1,one_pos,by funext i; simp [wager,diff,he]⟩

theorem single (hk : Channel K) (hr : ∀ x, 0 < r x) (i : Bool) (p : Bool → ℝ)
    (hp : ∀ j, 0 ≤ p j) :
    value (wager r) {i} p = value (coarse (wager r) K) {i} p := by
  have he (y) : Agrees (wager r) K {i} p y := by
    apply (signs y).mpr
    intro x z _ _
    cases i <;> simp only [cost,sum_singleton,diff,wager,Bool.false_eq_true,ite_true,ite_false,
      sub_zero,mul_neg,mul_one,neg_mul,neg_neg]
    · exact mul_nonneg (mul_nonneg (hp _) (hr _).le) (mul_nonneg (hp _) (hr _).le)
    exact mul_self_nonneg _
  rw [← hk.total_ceiling]
  exact sum_congr rfl fun y _ => ((hk.agrees y).mp (he y)).symm

theorem wager_exact (hk : Channel K) (hr : ∀ x, 0 < r x) :
    Transfers (wager r) (coarse (wager r) K) 0 ↔
      ∀ y x z, 0 < K x y → 0 < K z y → r x = r z := by
  simp only [binary_iff hk,odds_iff hr]

theorem wager_memory (Y : Type*) [Fintype Y] (hr : ∀ x, 0 < r x)
    (hi : Function.Injective r) :
    (∃ K : X → Y → ℝ, Channel K ∧ Transfers (wager r) (coarse (wager r) K) 0) ↔
      Fintype.card X ≤ Fintype.card Y := by
  constructor
  · rintro ⟨K,hk,ht⟩
    obtain ⟨c,hc,_⟩ := purify hk ht
    apply Fintype.card_le_of_injective c
    intro x z he
    exact hi ((wager_exact hk hr).mp ht _ x z (hc x) (by rw [he]; exact hc z))
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨_,observed e,(wager_exact (observed e) hr).mpr ?_⟩
  intro y x z hx hz
  have hs (u : X) (hu : 0 < observe e u y) : e u = y := by
    by_contra hn
    simp [observe,hn] at hu
  exact congrArg r (e.injective ((hs x hx).trans (hs z hz).symm))

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
