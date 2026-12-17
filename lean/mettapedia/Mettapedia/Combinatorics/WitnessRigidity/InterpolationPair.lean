import Mettapedia.Combinatorics.WitnessRigidity.InterpolationRule

/-!
# Disjoint slices of an agreement event

Distinct residuals give disjoint success events on the other
blocks. The two events together fit inside one success event for
the shorter problem.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

namespace Interpolation

variable {B K : Type*} [Field K] [Fintype B] [DecidableEq B]
  {X : B → Type*} {V : (i : B) → Submodule K (X i → K)}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  {f : ∀ i, X i → K} {R : B → Rule V} {S : Finset B} {b : B}

theorem refresh (g : (∀ i, X i) → ℝ) (b : B) :
    (𝔼 u, 𝔼 x, g (Function.update x b u)) = 𝔼 x, g x := by
  let swap (p : X b × (∀ i, X i)) := (p.2 b,Function.update p.2 b p.1)
  have inv : Function.Involutive swap := by
    rintro ⟨u,x⟩
    simp [swap,Function.update_idem]
  have eq := Fintype.sum_equiv inv.toPerm
    (fun p => g (Function.update p.2 b p.1)) (fun p => g p.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp_rw [Fintype.expect_eq_sum_div_card,← sum_div,eq,sum_const,card_univ,nsmul_eq_mul]
  field_simp

noncomputable def prob (f : ∀ i, X i → K) (R : B → Rule V) (S : Finset B) :=
  𝔼 x, hit (correct f R S x)

noncomputable def slice (f : ∀ i, X i → K) (R : B → Rule V) (S : Finset B) (b : B) (u : X b) :=
  𝔼 x, hit (correct f R S (Function.update x b u))

theorem sliced (f : ∀ i, X i → K) (R : B → Rule V) (S : Finset B) (b : B) :
    (𝔼 u, slice f R S b u) = prob f R S := refresh (fun x => hit (correct f R S x)) b

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem two_points (hb : b ∈ S) {u v : X b} (ne : key f R b u ≠ key f R b v)
    (x : ∀ i, X i) :
    hit (correct f R S (Function.update x b u)) + hit (correct f R S (Function.update x b v)) ≤
      hit (correct f (interpolate f R b u v) (S.erase b) x) := by
  by_cases hu : correct f R S (Function.update x b u)
  · have no : ¬correct f R S (Function.update x b v) :=
      fun hv => ne ((signal hb hu).symm.trans (signal hb hv))
    rw [hit_true hu,hit_false no,hit_true (eliminate hb ne (Or.inl rfl) hu),add_zero]
  rw [hit_false hu,zero_add]
  by_cases hv : correct f R S (Function.update x b v)
  · rw [hit_true hv,hit_true (eliminate hb ne (Or.inr rfl) hv)]
  rw [hit_false hv]
  exact hit_nonneg _

omit [∀ i, Nonempty (X i)] in
theorem combined (hb : b ∈ S) {u v : X b} (ne : key f R b u ≠ key f R b v) :
    slice f R S b u + slice f R S b v ≤ prob f (interpolate f R b u v) (S.erase b) := by
  unfold slice prob
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => two_points hb ne x

omit [∀ i, Nonempty (X i)] in
theorem selected (hb : b ∈ S) {u v : X b} (ne : key f R b u ≠ key f R b v)
    (eq : slice f R S b u + slice f R S b v = prob f (interpolate f R b u v) (S.erase b))
    (x : ∀ i, X i) (h : correct f (interpolate f R b u v) (S.erase b) x) :
    ((R b).rest b).eval x = key f R b u ∨ ((R b).rest b).eval x = key f R b v := by
  by_contra! no
  have off : ¬correct f R S (Function.update x b u) := fun hu => no.1 (signal hb hu)
  have out : ¬correct f R S (Function.update x b v) := fun hv => no.2 (signal hb hv)
  unfold slice prob at eq
  rw [← expect_add_distrib] at eq
  exact (expect_lt_expect (fun y _ => two_points hb ne y) ⟨x,mem_univ _,by simp [off,out,h]⟩).ne eq

end Interpolation

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
