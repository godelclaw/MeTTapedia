import Mettapedia.Combinatorics.WitnessRigidity.ServiceColumns

/-!
# Lines and two-step shortcuts for independent product offers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

def atSite (w : Z → ℚ) (a : Fin n → Z) (i : Fin n) (z : Z) :=
  weight n w (Function.update a i z)

theorem atSite_self (w : Z → ℚ) (a : Fin n → Z) (i : Fin n) :
    atSite w a i (a i) = weight n w a := by simp [atSite]

theorem atSite_le (hw : ∀ z, 0 ≤ w z) (a : Fin n → Z) (i : Fin n)
    {t u : Z} (hu : w t ≤ w u) : atSite w a i t ≤ atSite w a i u := by
  simp only [atSite,weight_update]
  exact mul_le_mul_of_nonneg_right hu (prod_nonneg fun _ _ => hw _)

theorem atSite_lt (hw : ∀ z, 0 ≤ w z) (ha : 0 < weight n w a) (i : Fin n)
    {t u : Z} : atSite w a i t < atSite w a i u ↔ w t < w u := by
  simp only [atSite,weight_update]
  exact mul_lt_mul_iff_left₀ (prod_pos fun j _ =>
    lt_of_le_of_ne (hw _) (Ne.symm (prod_ne_zero_iff.mp ha.ne' j (mem_univ _))))

theorem atSite_eq (hw : ∀ z, 0 ≤ w z) (ha : 0 < weight n w a) (i : Fin n)
    {t u : Z} : atSite w a i t = atSite w a i u ↔ w t = w u := by
  simp only [le_antisymm_iff,← not_lt,atSite_lt hw ha i]

def Line (A B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (n b : ℕ) :=
  ∃ (y : Fin n → Z) (i : Fin n) (L : Finset Z), L.card ≤ b ∧
    ∃ u v, k < atSite w y i u ∧ atSite w y i v < k ∧ pathOn A B L u v

def Corner (B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (n : ℕ) :=
  ∃ (y : Fin n → Z) (i j : Fin n), j ≠ i ∧ weight n w y = k ∧
    (∃ u, B u (y j) ∧ w (y j) < w u) ∧ (∃ v, B (y i) v ∧ w v < w (y i))

theorem corner {y : Fin n → Z} {i j : Fin n} {u t s v : Z}
    (hne : j ≠ i) (hy : weight n w y = k)
    (hu : B u t) (ht : w t = w (y j)) (he : w t < w u)
    (hv : B s v) (hs : w s = w (y i)) (hx : w v < w s) :
    Corner B w k n := by
  let z := Function.update (Function.update y j t) i s
  have hw (l : Fin n) : w (z l) = w (y l) := by
    by_cases h : l = i
    · simpa [h,z] using hs
    by_cases h' : l = j
    · simpa [h',z,hne] using ht
    simp [z,h,h']
  have hz : weight n w z = weight n w y := prod_congr rfl fun l _ => hw l
  exact ⟨z,i,j,hne,hz.trans hy,⟨u,by simpa [z,hne] using hu,by simpa [z,hne] using he⟩,
    v,by simpa [z] using hv,by simpa [z] using hx⟩

theorem single_path {u v : Z} {L : Finset Z} (h : B u v) (hv : v ∈ L) :
    pathOn A B L u v :=
  Relation.ReflTransGen.single (Or.inr ⟨hv,h⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
