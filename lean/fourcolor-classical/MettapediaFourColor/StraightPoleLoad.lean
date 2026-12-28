import MettapediaFourColor.StraightPolePortion

/-!
# Bound the total charge at one selected vertex
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

/-- An edge of the neighbourhood inside s. -/
def Linked (G : SimpleGraph W) (s : Finset W) (x : W) :=
  ∃ a ∈ links G s x, ∃ b ∈ links G s x, G.Adj a b

variable {N : W → ℕ}

structure Prices (G : SimpleGraph W) (s : Finset W) (w N : W → ℕ) : Prop where
  degree : ∀ x ∈ s, (links G s x).card ≤ N x
  full : ∀ x ∈ s, w x ≤ 75
  edge : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → w x + w y ≤ 149
  corner : ∀ x ∈ s, N x = 2 → Linked G s x → w x ≤ 60
  triple : ∀ x ∈ s, N x = 3 → w x ≤ 50
  four : ∀ x ∈ s, N x = 4 → w x ≤ 35
  small : ∀ x ∈ s, N x ≤ 4

def side (u : ℕ) := min 75 (149 - u)
def extra (u : ℕ) := if u = 75 then 3 else 0
def bound (u d p : ℕ) := 2*u + p * (2 * min u (side u)) + (d-p) * side u

theorem price_test (u d p : ℕ) (full : u ≤ 75) (le : p ≤ d) (two : p ≤ 2)
    (corner : d = 2 → p = 2 → u ≤ 60) (triple : d = 3 → u ≤ 50)
    (four : d = 4 → u ≤ 35) (small : d ≤ 4) :
    bound u d p + extra u ≤ 375 := by
  interval_cases d <;> interval_cases p <;> simp [bound,side,extra] <;> split_ifs <;> omega

variable (opt : Best G s w I) (price : Prices G s w N) (hx : x ∈ I)
include opt price hx

theorem Best.load :
    loadAt G s I w x ≤ bound (w x) (N x) (exclusive G s I x).card := by
  let R := links G s x
  let P := exclusive G s I x
  have sub : P ⊆ R := exclusive_subset G s I x
  have mx := opt.subset hx
  have cap (y) (h : y ∈ R) : w y ≤ side (w x) := by
    obtain ⟨my,xy⟩ := Finset.mem_filter.mp h
    exact le_min (price.full y my) (by have := price.edge x mx y my xy; omega)
  unfold loadAt portion bound
  have filter : s.filter (· ∈ links G s x) = R := by
    ext y
    simp only [Finset.mem_filter,R,and_iff_right_iff_imp]
    exact fun h => links_subset s x h
  rw [← Finset.sum_filter,filter]
  change 2 * w x + (∑ y ∈ R, if y ∈ P then 2 * w y else w y) ≤ _
  rw [← Finset.sum_sdiff sub,add_comm (∑ _y ∈ R \ P, _), ← add_assoc]
  apply Nat.add_le_add (Nat.add_le_add_left _ _)
  · calc
      _ ≤ ∑ _y ∈ R \ P, side (w x) := by
        apply Finset.sum_le_sum
        intro y my
        obtain ⟨inR,out⟩ := Finset.mem_sdiff.mp my
        rw [ite_eq_right out]
        exact cap y inR
      _ ≤ (N x - P.card) * side (w x) := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (price.degree x mx) _)
  calc
    _ ≤ ∑ _y ∈ P, 2 * min (w x) (side (w x)) := by
      apply Finset.sum_le_sum
      intro y my
      rw [ite_eq_left my]
      exact Nat.mul_le_mul_left 2 (le_min (opt.below hx my) (cap y (sub my)))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

end
end FourColor.Augment.Local.Straight.Surround.Selection
