import Mettapedia.Combinatorics.WitnessRigidity.TensorTrial

/-!
# Product tests on disjoint variables
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {p : Test n} {q : Test k}

theorem shift_rename (u : Fin n → Fin k) (p : Test n) (x : Point k) :
    shift x (rename u p) = rename u (shift (x ∘ u) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,shift_C,shift_C,rename_C]
  | add p q a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul_X p i a => rw [map_mul,map_mul,map_mul,map_mul,a,rename_X,shift_X,shift_X,
      map_add,rename_X,rename_C];rfl

theorem pull {u : Fin n → Fin k} (h : Function.Injective u) (b : p ≠ 0) (x : Point k) :
    score (rename u p) x ≤ score p (x ∘ u) := by
  have a : rename u p ≠ 0 := (map_ne_zero_iff _ (rename_injective u h)).mpr b
  obtain ⟨e,j,v⟩ := least a x
  have c := mem_support_iff.mpr j
  rw [shift_rename,support_rename_of_injective h] at c
  obtain ⟨d,y,rfl⟩ := mem_image.mp c
  rw [Finsupp.degree_mapDomain] at v
  have g := dominates b _ _ (mem_support_iff.mp y)
  rw [v] at g
  exact g

def both (p : Test n) (q : Test k) : Test (n+k) :=
  rename (axes n k ∘ Sum.inr) p * rename (axes n k ∘ Sum.inl) q

theorem escapes (a : p ≠ 0) (b : q ≠ 0) : both p q ≠ 0 := by
  exact mul_ne_zero
    ((map_ne_zero_iff _ (rename_injective _ ((axes n k).injective.comp Sum.inr_injective))).mpr a)
    ((map_ne_zero_iff _ (rename_injective _ ((axes n k).injective.comp Sum.inl_injective))).mpr b)

theorem both_rate (p : Test n) (q : Test k) :
    rate p.totalDegree * rate q.totalDegree ≤ rate (both p q).totalDegree := by
  rw [← rate_add]
  exact rate_anti ((totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_rename_le _ _) (totalDegree_rename_le _ _)))

theorem both_score (a : p ≠ 0) (b : q ≠ 0) (x : Point n) (t : Point k) :
    score (both p q) (join x t) ≤ score p x * score q t := by
  have h := (axes n k).injective.comp Sum.inr_injective
  have l := (axes n k).injective.comp Sum.inl_injective
  apply (score_mul ((map_ne_zero_iff _ (rename_injective _ h)).mpr a)
    ((map_ne_zero_iff _ (rename_injective _ l)).mpr b) _).trans
  apply mul_le_mul _ _ (score_pos _ _).le (score_pos _ _).le
  · simpa only [show join x t ∘ (axes n k ∘ Sum.inr) = x from funext (right x t)]
      using pull h a (join x t)
  simpa only [show join x t ∘ (axes n k ∘ Sum.inl) = t from funext (left x t)]
    using pull l b (join x t)

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
