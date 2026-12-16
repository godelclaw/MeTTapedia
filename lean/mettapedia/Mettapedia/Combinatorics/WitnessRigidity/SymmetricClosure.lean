import Mettapedia.Combinatorics.WitnessRigidity.LayerDerivative

/-!
# Finite-degree closure for arbitrary unions of Boolean layers

Srinivasan and Venkitesh, Question 1.4 (arXiv:2111.05445).
For each possible number of exchange derivatives test a single
prescribed interpolation problem on a box with at most (n+1)²
entries per axis of its evaluation matrix. The set of prescribed
layers is arbitrary. No lower bound on n or distance of the layers
from the boundary is needed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}

/-- The box test for failure of closure. All labels outside the
surviving cube are ignored by the interpolation equations. -/
def Witness (K : Type*) [Field K] (p n d : ℕ) (E : Set ℕ) (j : ℕ) : Prop :=
  ∃ s, s ≤ d ∧ s ≤ j ∧ j+s ≤ n ∧
    ConstantTest (box K p (n-2*s)) (d-s) (shift E s) (j-s)

variable {p : ℕ}

theorem Witness.step (hd : 0 < d) (hj : 0 < j) (hn : j < n)
    (h : Witness K p (n-2) (d-1) (shift E 1) (j-1)) :
    Witness K p n d E j := by
  obtain ⟨s,a,b,c,t⟩ := h
  refine ⟨s+1,by omega,by omega,by omega,?_⟩
  rw [shift_once] at t
  rwa [show n-2*(s+1) = n-2-2*s by omega,show d-(s+1) = d-1-s by omega,
    show j-(s+1) = j-1-s by omega]

theorem Witness.cases (h : Witness K p n d E j) :
    (j ≤ n ∧ ConstantTest (box K p n) d E j) ∨
    (0 < d ∧ 0 < j ∧ j < n ∧ Witness K p (n-2) (d-1) (shift E 1) (j-1)) := by
  obtain ⟨s,a,b,c,t⟩ := h
  cases s with
  | zero => exact Or.inl ⟨by omega,by simpa using t⟩
  | succ s =>
    refine Or.inr ⟨by omega,by omega,by omega,s,by omega,by omega,by omega,?_⟩
    rwa [shift_once,show n-2-2*s = n-2*(s+1) by omega,show d-1-s = d-(s+1) by omega,
      show j-1-s = j-(s+1) by omega]

theorem Separates.witness (p : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card ι = n)
    (h : Separates K ι d E j) : Witness K p n d E j := by
  induction d using Nat.strong_induction_on generalizing ι j n E with
  | h d ih =>
    obtain ⟨g,hg,z,x,hx,ne⟩ := h
    by_cases same : ∀ y, y.card = j → g y = g x
    · have hj : j ≤ n := hx ▸ card ▸ card_le_univ x
      exact ⟨0,Nat.zero_le _,Nat.zero_le _,hj,by
        simpa using constant_test_of_constant p card hg z hx ne same⟩
    push Not at same
    obtain ⟨y,hy,diff⟩ := same
    obtain ⟨hd,hj,hn,a,b,ab,sub⟩ := descend hg z hy hx diff
    rw [card] at hn
    exact Witness.step hd hj hn
      (ih (d-1) (by omega) ((rest_card ab).trans (congrArg (· - 2) card)) sub)

theorem Witness.separates [Fact p.Prime] [CharP K p] (card : Fintype.card ι = n)
    (h : Witness K p n d E j) : Separates K ι d E j := by
  induction d using Nat.strong_induction_on generalizing ι j n E with
  | h d ih =>
    rcases h.cases with ⟨hj,t⟩|⟨hd,hj,hn,sub⟩
    · exact t.separates card hj
    have sz : 1 < (univ : Finset ι).card := by rw [card_univ,card]; omega
    obtain ⟨a,_,b,_,ab⟩ := one_lt_card.mp sz
    have r := ascend ab (ih (d-1) (by omega)
      ((rest_card ab).trans (congrArg (· - 2) card)) sub)
    rwa [Nat.sub_add_cancel hd,Nat.sub_add_cancel hj] at r

theorem separation_iff (p : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card ι = n) :
    Separates K ι d E j ↔ Witness K p n d E j :=
  ⟨Separates.witness p card,Witness.separates card⟩

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
