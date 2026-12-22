import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Independent choices from two columns per site

Two coefficient lists are balanced if every site with both coefficients
nonzero has another such site with the opposite first coefficient.
In characteristic three this expresses a two-sided legality test.
The independent selection argument specializes the one used on the
OpenGoat ternary quadratic question in the Jacobian bound (409cac8ba66d).
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross
open Finset Module
variable {F I Y : Type*} [Field F] [Fintype I] [AddCommGroup Y] [Module F Y]

def Balanced (a b : I → F) :=
  ∀ i, a i ≠ 0 → b i ≠ 0 → ∃ j, j ≠ i ∧ a j = -a i ∧ b j ≠ 0

def Sound (F : Type*) [Field F] [Module F Y] (A B : I → Y) :=
  ∀ a b : I → F, ∑ i, (a i • A i + b i • B i) = 0 → Balanced a b

def select (c : I → Bool) (A B : I → Y) (i : I) := if c i then A i else B i

def Independent (F : Type*) [Field F] [Module F Y] (u : I → Y) (S : Finset I) :=
  ∀ g : I → F, ∑ j ∈ S, g j • u j = 0 → ∀ j ∈ S, g j = 0

variable {A B : I → Y} {c : I → Bool} {S : Finset I} {i : I}

omit [Fintype I] in
theorem insert_step {u : I → Y} [DecidableEq I] (h : Independent F u S) (n : i ∉ S)
    (fresh : ¬ ∃ g : I → F, ∑ j ∈ S, g j • u j = u i) :
    Independent F u (insert i S) := by
  intro g e
  rw [sum_insert n] at e
  have z : g i = 0 := by
    by_contra v
    apply fresh
    refine ⟨fun j => -(g i)⁻¹ * g j,?_⟩
    simp only [mul_smul,← smul_sum]
    rw [eq_neg_of_add_eq_zero_right e,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ v]
  rw [z,zero_smul,zero_add] at e
  intro j hj
  rcases mem_insert.mp hj with rfl|m
  · exact z
  exact h g e _ m

/-- A missing site can always be added. If both columns were represented,
one could cancel their sum using only a single column at each old site. -/
theorem next (h : Sound F A B) (c : I → Bool) (n : i ∉ S) :
    ∃ b : Bool, ¬ ∃ g : I → F, ∑ j ∈ S, g j • select c A B j = if b then A i else B i := by
  classical
  by_contra! e
  obtain ⟨g,u⟩ := e true
  obtain ⟨f,v⟩ := e false
  simp only [↓reduceIte,Bool.false_eq_true] at u v
  let l (j) := if j ∈ S then -(g j + f j) else 0
  let a (j) : F := (if j = i then 1 else 0) + if c j then l j else 0
  let b (j) : F := (if j = i then 1 else 0) + if c j then 0 else l j
  have q (j) : a j • A j + b j • B j =
      (if j = i then A i + B i else 0) + l j • select c A B j := by
    by_cases t : j = i
    · subst j; simp [a,b,l,n]
    · cases z : c j <;> simp [a,b,select,t,z]
  have zero : ∑ j, (a j • A j + b j • B j) = 0 := by
    simp only [q,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    simp only [l,ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,
      neg_smul,add_smul,sum_neg_distrib,sum_add_distrib,u,v,add_neg_cancel]
  have a1 : a i = 1 := by simp [a,l,n]
  have b1 : b i = 1 := by simp [b,l,n]
  obtain ⟨j,ne,y,w⟩ := h a b zero i (by rw [a1]; exact one_ne_zero)
    (by rw [b1]; exact one_ne_zero)
  rw [a1] at y
  cases t : c j <;> simp [a,b,ne,t] at y w

theorem transversal (h : Sound F A B) : ∃ c, LinearIndependent F (select c A B) := by
  classical
  have build (T : Finset I) : ∃ c, Independent F (select c A B) T := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => false,by simp [Independent]⟩
    | @insert j S n ih =>
      obtain ⟨c,m⟩ := ih
      obtain ⟨b,t⟩ := next h c n
      let d := Function.update c j b
      have eq (g : I → F) : ∑ i ∈ S, g i • select d A B i = ∑ i ∈ S, g i • select c A B i := by
        exact sum_congr rfl fun i hi => by simp [d,select,ne_of_mem_of_not_mem hi n]
      refine ⟨d,insert_step ?_ n ?_⟩
      · intro g e
        exact m g ((eq g).symm.trans e)
      · rintro ⟨g,e⟩
        exact t ⟨g,by simpa [d,select] using (eq g).symm.trans e⟩
  obtain ⟨c,k⟩ := build univ
  exact ⟨c,Fintype.linearIndependent_iff.mpr fun g e j => k g e j (mem_univ _)⟩

theorem full [FiniteDimensional F Y] {u : I → Y} (ind : LinearIndependent F u)
    (cap : finrank F Y ≤ Fintype.card I) : Function.Surjective (Fintype.linearCombination F u) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have r := LinearMap.finrank_range_of_inj ind.fintypeLinearCombination_injective
  rw [finrank_pi] at r
  exact le_antisymm (Submodule.finrank_le _) (cap.trans_eq r.symm)

end Mettapedia.Combinatorics.WitnessRigidity.Cross
