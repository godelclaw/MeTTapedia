import Mettapedia.Combinatorics.WitnessRigidity.ProfileGraph
import Mettapedia.Combinatorics.WitnessRigidity.ProfileFull
import Mettapedia.Combinatorics.WitnessRigidity.ProfilePotts

/-!
# Finite lower bound, including repetitions and padding

One group of ten vertices consists of two roots, three subdivision
vertices, and five leaves. Each graph contains one such group for
every element of the set carrying the three involutions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open DynamicCover Finset
open scoped Classical

universe u

def Enough (G : Graph) (q : ℝ) :=
  ∀ (K : Type u) [Field K], 0 < G.cost K ∧ (G.cost K : ℝ) * q ≤ G.count

def Condition (m : ℕ) (r : ℝ) :=
  (↑(3 * 2^m * (m+1) : ℕ) : ℝ) * (3 * (2/3 : ℝ)^(2*m+1)) ≤
    (1-r) * r^(2*m)

namespace Tree
variable {R : Type} {n : ℕ} (T : Tree R n)

theorem no_loop (a : Site R) : ¬T.adj a a := by cases a <;> exact id

/-- Tagged copies have no new reduced relations. -/
def copies (d : ℕ) : Tree (Fin d × R) n where
  gen i x := (x.1, T.gen i x.2)
  inv i x := Prod.ext rfl (T.inv i x.2)
  free x l red le eq := by
    refine T.free x.2 l red le ?_
    have aux (w : List Colour) (y : Fin d × R) :
        (follow (fun i z => (z.1, T.gen i z.2)) y w).2 = follow T.gen y.2 w := by
      induction w generalizing y with
      | nil => rfl
      | cons i l ih => rw [follow, follow, ih]
    exact (aux l x).symm.trans (congrArg Prod.snd eq)

variable [Fintype R] [Nonempty R]

def exampleGraph (a b : ℕ) : Graph := corona T.adj T.symmetric T.no_loop a b

omit [Nonempty R] in
theorem sizes (a b : ℕ) :
    Fintype.card (T.exampleGraph a b).A = 5 * Fintype.card R + a ∧
    Fintype.card (T.exampleGraph a b).B = 5 * Fintype.card R + b := by
  change Fintype.card (Site R ⊕ Fin a) = _ ∧ Fintype.card (Site R ⊕ Fin b) = _
  simp [Site, Root, Edge, Fintype.card_sum, Fintype.card_prod]
  omega

theorem finite_bound {m t : ℕ} {r q : ℝ} (depth : m+1 ≤ n) (depth' : 2*t ≤ n)
    (hr : 0 < r) (test : Condition m r) (hq : 0 ≤ q)
    (balance : 3^2 * factor t ^ 3 * q ≤ (3*r)^5) (a b : ℕ) :
    Enough.{u} (T.exampleGraph a b) (q ^ Fintype.card R) := by
  let G := T.exampleGraph a b
  let d := Fintype.card R
  have high : (3*r)^(5*d) ≤ G.count := by
    have low := T.full_count depth hr test
    have e : Fintype.card (Site R) = 5*d := by
      simp [Site, Root, Edge, Fintype.card_sum, Fintype.card_prod, d]
      omega
    rw [e] at low
    apply low.trans
    have hi : hits (Full T.adj) ≤ G.count := by
      convert corona_count T.adj T.symmetric T.no_loop a b using 2; rfl
    exact_mod_cast hi
  intro K _
  have small : (G.cost K : ℝ) ≤ (3^2 * factor t ^ 3)^d := by
    have card := T.column_bound depth'
    have h : (G.cost K : ℝ) ≤ hits (Proper T.adj) := by
      have hi : G.cost K ≤ hits (Proper T.adj) := by
        convert corona_cost T.adj T.symmetric T.no_loop a b K using 2; rfl
      exact_mod_cast hi
    apply (h.trans card).trans_eq
    rw [mul_pow, ← pow_mul, ← pow_mul]
    simp [Root, Edge, Fintype.card_prod, d, Nat.mul_comm]
  have count : 0 < G.count := by
    exact_mod_cast (show (0:ℝ) < G.count from (by positivity : 0 < (3*r)^(5*d)).trans_le high)
  refine ⟨G.positive K count, ?_⟩
  apply (mul_le_mul_of_nonneg_right small (pow_nonneg hq d)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by have := factor_pos t; positivity) balance d).trans
  rwa [← pow_mul]

end Tree

theorem repeated {m t : ℕ} {r q : ℝ} (hr : 0 < r) (test : Condition m r)
    (hq : 0 ≤ q) (balance : 3^2 * factor t ^ 3 * q ≤ (3*r)^5) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k → ∀ a b : ℕ, ∃ G : Graph,
      Fintype.card G.A = 5 * (k*d) + a ∧ Fintype.card G.B = 5 * (k*d) + b ∧
      Enough.{u} G (q ^ (k*d)) := by
  let n := m+1+2*t
  let T := Truncation.tree n
  let R := Equiv.Perm (Truncation.Ball n)
  refine ⟨Fintype.card R, Fintype.card_pos, ?_⟩
  intro k hk a b
  have _ : NeZero k := ⟨hk.ne'⟩
  have sizes := (T.copies k).sizes a b
  have bound := (T.copies k).finite_bound (by unfold n; omega : m+1 ≤ n)
    (by unfold n; omega : 2*t ≤ n) hr test hq balance a b
  rw [Fintype.card_prod, Fintype.card_fin] at sizes bound
  exact ⟨_, sizes.1, sizes.2, bound⟩

end Mettapedia.Combinatorics.WitnessRigidity.Profile
