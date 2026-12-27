import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetGate

/-!
# The exact common-order test for a conditional equality on one side
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}
variable [LinearOrder X] [LinearOrder Y]
variable {a : X → ℝ} {V : Y → Prop}

def OneSign (a : X → ℝ) := (∀ x, 0 ≤ a x) ∨ ∀ x, a x ≤ 0

def Constant (V : Y → Prop) := (∀ y, V y) ∨ ∀ y, ¬ V y

omit [Fintype X] [Fintype Y] in
theorem Both.sign (h : Both (gate a V)) (hv : ¬ Constant V) : OneSign a := by
  obtain ⟨v,hv'⟩ := not_forall.mp (mt Or.inl hv)
  obtain ⟨y,hy⟩ := not_forall.mp (mt Or.inr hv)
  have hy' := not_not.mp hy
  by_contra hn
  obtain ⟨x,hx⟩ := not_forall.mp (mt Or.inl hn)
  obtain ⟨u,hu⟩ := not_forall.mp (mt Or.inr hn)
  have ht := lt_of_not_ge hx
  have hs := lt_of_not_ge hu
  have h₀ (hc : (x,y) ≤ (u,v) ∨ (u,v) ≤ (x,y)) : False := by
    have hh := h.2.exchange hc (by simpa [gate,hy',hv'] using hs.le)
    exact hx (by simpa [gate,hy',hv'] using hh)
  have h₁ (hc : (u,y) ≤ (x,v) ∨ (x,v) ≤ (u,y)) : False := by
    have hh := h.1.exchange hc (by simpa [gate,hy',hv'] using ht.le)
    exact hu (by simpa [gate,hy',hv'] using hh)
  rcases le_total x u with hxu|hxu <;> rcases le_total y v with hyv|hyv
  · exact h₀ (.inl ⟨hxu,hyv⟩)
  · exact h₁ (.inr ⟨hxu,hyv⟩)
  · exact h₁ (.inl ⟨hxu,hyv⟩)
  · exact h₀ (.inr ⟨hxu,hyv⟩)

/-- Both directions are interpreted separately. A common upper bound
test on one side and a common lower bound test on the other may
start with different couplings. -/
theorem fair :
    Both (gate a V) ↔ Constant V ∨ OneSign a ∧ Opposed (fun x => a x ≠ 0) V := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hn => ⟨h.sign hn,h.opposed⟩
  rintro (hv|⟨hs,ho⟩)
  · rcases hv with ht|ht
    · exact Both.additive a (fun _ => 0) (by intros; simp [gate,ht])
    · exact Both.additive (fun _ => 0) (fun _ => 0) (by intros; simp [gate,ht])
  rcases hs with h|h
  · refine ⟨ho.positive h,Fits.loose ?_⟩
    intro z
    by_cases hz : V z.2 <;> simp [gate,hz,h]
  · refine ⟨Fits.loose ?_,?_⟩
    · intro z
      by_cases hz : V z.2 <;> simp [gate,hz,h]
    · rw [gate_neg]
      have ht : Opposed (fun x => (-a) x ≠ 0) V := by simpa using ho
      exact ht.positive (fun x => neg_nonneg.mpr (h x))

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
