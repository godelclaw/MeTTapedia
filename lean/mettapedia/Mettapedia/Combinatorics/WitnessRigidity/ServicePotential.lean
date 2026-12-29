import Mettapedia.Combinatorics.WitnessRigidity.ServiceBlocks

/-!
# A product of Bellman values controls each interleaved move
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
variable {M : (I → Z) → I → C} {S : Finset I} {a : I → Z} {i : I} {c : C}
variable {o : I → J} {w : J → C → Z → ℚ} {g : J → ℚ → ℚ} {p : J → ℚ}
variable {T : J → ℕ → ℚ → ℚ}

structure MaxValue (w : J → C → Z → ℚ) (g : J → ℚ → ℚ) (T : J → ℕ → ℚ → ℚ) : Prop where
  positive : ∀ j c z, 0 ≤ w j c z
  start : ∀ j p, T j 0 p = g j p
  nonneg : ∀ j n p, 0 ≤ p → 0 ≤ T j n p
  upper : ∀ j n p c, ∑ z, T j n (p * w j c z) ≤ T j (n+1) p
  sharp : ∀ j n p, ∃ c, ∑ z, T j n (p * w j c z) = T j (n+1) p

def potential (o : I → J) (T : J → ℕ → ℚ → ℚ) (S : Finset I) (p : J → ℚ) :=
  ∏ j, T j (sites o S j).card (p j)

omit [Fintype I] [Fintype J] in
theorem MaxValue.advance_nonneg (h : MaxValue w g T) (hp : ∀ j, 0 ≤ p j)
    (j : J) (c : C) (z : Z) (k : J) : 0 ≤ advance w p j c z k := by
  by_cases e : k = j
  · subst k
    simpa [advance] using mul_nonneg (hp j) (h.positive j c z)
  simpa [advance,e] using hp k

omit [Fintype I] in
theorem potential_move (hi : i ∉ S) {R : ℚ → ℚ → Prop}
    (hr : ∀ x y t, R x y → 0 ≤ t → R (x*t) (y*t)) (h : MaxValue w g T)
    (hp : ∀ j, 0 ≤ p j)
    (hc : R (∑ z, T (o i) (sites o S (o i)).card (p (o i) * w (o i) c z))
      (T (o i) ((sites o S (o i)).card+1) (p (o i)))) :
    R (∑ z, potential o T S (advance w p (o i) c z)) (potential o T (insert i S) p) := by
  let t := ∏ j ∈ univ.erase (o i), T j (sites o S j).card (p j)
  have he (z) : potential o T S (advance w p (o i) c z) =
      T (o i) (sites o S (o i)).card (p (o i) * w (o i) c z) * t := by
    rw [potential,← mul_prod_erase _ _ (mem_univ (o i))]
    congr 1
    · simp [advance]
    apply prod_congr rfl
    intro j hj
    simp [advance,(mem_erase.mp hj).1]
  have hs : potential o T (insert i S) p =
      T (o i) ((sites o S (o i)).card+1) (p (o i)) * t := by
    rw [potential,← mul_prod_erase _ _ (mem_univ (o i))]
    congr 1
    · simp [sites,filter_insert,hi]
    apply prod_congr rfl
    intro j hj
    simp [sites,filter_insert,Ne.symm (mem_erase.mp hj).1]
  simp only [he,hs,← sum_mul]
  exact hr _ _ _ hc (prod_nonneg fun j _ => h.nonneg _ _ _ (hp j))

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
