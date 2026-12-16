import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mettapedia.Combinatorics.WitnessRigidity.FiberGeometry

/-!
# Updating all statistics of restriction multiplicities

Use a functional on integer test functions so that a single
recurrence determines the entire histogram. A thin attachment
replicates every nonabsorbing entry and enlarges the sole
absorbing entry by the same factor.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}
variable {d : Bool → ℕ} {m i j : ℕ}

abbrev Statistic := (ℕ → ℤ) → ℤ

noncomputable def score (D : Diagram) : Statistic :=
  fun φ => ∑ r, φ (D.mass r)

def update (S : Statistic) (k n : ℕ) : Statistic :=
  fun φ => φ (2^(k+n)) + (2:ℤ)^n * (S φ - φ (2^k))

theorem Shape.box (h : D.Shape d) (r) : ∃ k, D.Box (D.cell r) k := by
  rcases r with b|i
  · exact ⟨_,h.fixed b⟩
  obtain ⟨k,_,v⟩ := h.live i
  exact ⟨k,v⟩

theorem Shape.copy_right (h : D.Shape d) (e : E.Thin a)
    {s : Code E.Live} (k : s ≠ .inl a) {z : Code (node a D E).Live}
    (j : ∀ (x : Code D.Live) (y : Code E.Live), step a x y = z ↔ x = r ∧ y = s) :
    (node a D E).mass z = D.mass r := by
  obtain ⟨i,f⟩ := h.box r
  exact (f.product_cell (e.point _ k) j).volume_eq.trans f.volume_eq.symm

theorem Shape.copy_left (h : E.Shape d) (e : D.Thin a)
    {s : Code E.Live} (k : r ≠ .inl a) {z : Code (node a D E).Live}
    (j : ∀ (x : Code D.Live) (y : Code E.Live), step a x y = z ↔ x = r ∧ y = s) :
    (node a D E).mass z = E.mass s := by
  obtain ⟨i,f⟩ := h.box s
  have := ((e.point _ k).product_cell f j).volume_eq
  rw [Nat.zero_add] at this
  exact this.trans f.volume_eq.symm

theorem score_eq (D : Diagram) (φ : ℕ → ℤ) (a : Bool) :
    D.score φ = φ (D.mass (.inl a)) + φ (D.mass (.inl (!a))) +
      ∑ i, φ (D.mass (.inr i)) := by
  unfold score
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  cases a <;> simp [add_comm]

theorem score_node (D E : Diagram) (φ : ℕ → ℤ) (a : Bool) :
    (node a D E).score φ =
      φ ((node a D E).mass (.inl a)) + φ ((node a D E).mass (.inl (!a))) +
      ((∑ i : D.Live, φ ((node a D E).mass (.inr (.inl i)))) +
      ((∑ j : E.Live, φ ((node a D E).mass (.inr (.inr (.inl j))))) +
      ∑ p : D.Live × E.Live, φ ((node a D E).mass (.inr (.inr (.inr p)))))) := by
  rw [score_eq _ _ a]
  congr 1
  change (∑ i : D.Live ⊕ E.Live ⊕ D.Live × E.Live, φ ((node a D E).mass (.inr i))) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]

theorem Thin.card (t : Formula D) (e : D.Thin a) :
    (Fintype.card D.Live : ℤ) + 1 = 2^D.n := by
  rw [e.exactSize]
  exact_mod_cast t.live_card

theorem Shape.score_right (h : D.Shape d) (t : Formula E) (e : E.Thin a) :
    (node a D E).score = update D.score (d a) E.n := by
  have x (i : D.Live) : (node a D E).mass (.inr (.inl i)) = D.mass (.inr i) :=
    h.copy_right e (s := .inl (!a)) (by simp) (fun _ _ => left_iff i)
  have y (j : E.Live) : (node a D E).mass (.inr (.inr (.inl j))) = D.mass (.inl (!a)) :=
    h.copy_right e (s := .inr j) (by simp) (fun _ _ => right_iff j)
  have z (i : D.Live) (j : E.Live) :
      (node a D E).mass (.inr (.inr (.inr (i,j)))) = D.mass (.inr i) :=
    h.copy_right e (s := .inr j) (by simp) (fun _ _ => pair_iff i j)
  have u := (h.attach_right t e).mass_constant a
  have v := h.copy_right e (s := .inl (!a)) (r := .inl (!a)) (z := .inl (!a))
    (by simp) (fun _ _ => neutral_iff)
  funext φ
  rw [score_node,Fintype.sum_prod_type,update,score_eq D φ a]
  simp only [x,y,z,u,v,h.mass_constant,bump,ite_true,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,← e.card t]
  ring

theorem Shape.score_left (h : E.Shape d) (t : Formula D) (e : D.Thin a) :
    (node a D E).score = update E.score (d a) D.n := by
  have x (i : D.Live) : (node a D E).mass (.inr (.inl i)) = E.mass (.inl (!a)) :=
    h.copy_left e (r := .inr i) (by simp) (fun _ _ => left_iff i)
  have y (j : E.Live) : (node a D E).mass (.inr (.inr (.inl j))) = E.mass (.inr j) :=
    h.copy_left e (r := .inl (!a)) (by simp) (fun _ _ => right_iff j)
  have z (i : D.Live) (j : E.Live) :
      (node a D E).mass (.inr (.inr (.inr (i,j)))) = E.mass (.inr j) :=
    h.copy_left e (r := .inr i) (by simp) (fun _ _ => pair_iff i j)
  have u := (h.attach_left t e).mass_constant a
  have v := h.copy_left e (s := .inl (!a)) (r := .inl (!a)) (z := .inl (!a))
    (by simp) (fun _ _ => neutral_iff)
  funext φ
  rw [score_node,Fintype.sum_prod_type_right,update,score_eq E φ a]
  simp only [x,y,z,u,v,h.mass_constant,bump,ite_true,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,← e.card t]
  ring

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
