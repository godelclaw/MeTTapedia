import Mettapedia.Combinatorics.WitnessRigidity.CrossMatching

/-!
# Exact form of a minimum-rank balanced kernel

Choose a basis by taking one column per site. The remaining columns,
expressed in that basis and negated, form a weighted matching. Isolated
sites have their other column zero. On a two-site block the first
columns agree and the second columns are proportional.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross
open Finset Module
variable {F I Y : Type*} [Field F] [Fintype I] [DecidableEq I]
  {c : I → Bool} {T : (I → F) →ₗ[F] I → F} {i j : I}

theorem expand (T : (I → F) →ₗ[F] I → F) (x : I → F) (i : I) :
    T x i = ∑ j, x j * entry T i j := by
  have e : ∑ j, x j • (unit j : I → F) = x := by
    ext k
    simp [Finset.sum_apply,unit,Pi.single_apply]
  conv => lhs; rw [← e,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,entry]

theorem Matching.row (h : Matching c T) (v : entry T i j ≠ 0) (x : I → F) :
    T x i = x j * entry T i j := by
  rw [expand, sum_eq_single j]
  · intro l _ n
    have e : entry T i l = 0 := Classical.byContradiction fun t =>
      n (h.unique (h.swap t) (h.swap v))
    rw [e,mul_zero]
  · simp

theorem Matching.graph (h : Matching c T) : Graph c T := by
  intro x i a b
  have xi : x i ≠ 0 := by cases z : c i <;> simp [select,z] at a b <;> assumption
  have ti : T x i ≠ 0 := by cases z : c i <;> simp [select,z] at a b <;> assumption
  obtain ⟨j,v⟩ : ∃ j, entry T i j ≠ 0 := by
    by_contra! e
    exact ti (by rw [expand];simp [e])
  rw [h.row v] at ti
  have y := left_ne_zero_of_mul ti
  have t : T x j ≠ 0 := by rw [h.row (h.swap v)];exact mul_ne_zero xi (h.swap v)
  have f := h.colors v
  refine ⟨j,fun e => f (congrArg c e.symm),?_,?_⟩
  · cases p : c i
    · have u : c j = true := by simpa [p] using f.symm
      simp [select,p,u,h.row (h.swap v),h.radial (h.swap v) u]
    · have u : c j = false := by simpa [p] using f.symm
      simp [select,p,u,h.row v,h.radial v p]
  · cases p : c j <;> simp [select,p,t,y]

theorem graph_iff [NeZero (2 : F)] : Graph c T ↔ Matching c T :=
  ⟨Graph.matching,Matching.graph⟩

variable [AddCommGroup Y] [Module F Y] {A B : I → Y}

def presentation (c : I → Bool) (T : (I → F) →ₗ[F] I → F) (A B : I → Y) : Prop :=
  ∀ x, Fintype.linearCombination F (select c A B) (T x) +
    Fintype.linearCombination F (select c B A) x = 0

omit [DecidableEq I] in
theorem swap_sum (A B : I → Y) (c : I → Bool) (a b : I → F) :
    (∑ i, (a i • A i + b i • B i)) =
      Fintype.linearCombination F (select c A B) (select c a b) +
      Fintype.linearCombination F (select c B A) (select c b a) := by
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases p : c i <;> simp [select,p,add_comm]

omit [DecidableEq I] [Field F] [Fintype I] in
theorem transpose (c : I → Bool) (a b : I → F) :
    select c (select c a b) (select c b a) = a := by
  ext i
  cases p : c i <;> simp [select,p]

omit [DecidableEq I] in
theorem present_iff (b : LinearIndependent F (select c A B)) (t : presentation c T A B) :
    Sound F A B ↔ Graph c T := by
  constructor
  · intro h x
    apply h
    rw [swap_sum A B c,transpose,transpose]
    exact t x
  · intro h a u e
    rw [swap_sum A B c] at e
    have k := b.fintypeLinearCombination_injective (add_right_cancel
      (e.trans (t (select c u a)).symm))
    have y := h (select c u a)
    rwa [← k,transpose,transpose] at y

theorem normal [NeZero (2 : F)] [FiniteDimensional F Y] (cap : finrank F Y ≤ Fintype.card I) :
    Sound F A B ↔ ∃ (c : I → Bool) (T : (I → F) →ₗ[F] I → F),
      LinearIndependent F (select c A B) ∧ presentation c T A B ∧ Matching c T := by
  constructor
  · intro h
    obtain ⟨c,b⟩ := transversal h
    let e := LinearEquiv.ofBijective (Fintype.linearCombination F (select c A B))
      ⟨b.fintypeLinearCombination_injective,full b cap⟩
    let T := -(e.symm.toLinearMap.comp (Fintype.linearCombination F (select c B A)))
    have t : presentation c T A B := by
      intro x
      change e (-e.symm _) + _ = 0
      rw [map_neg,e.apply_symm_apply,neg_add_cancel]
    exact ⟨c,T,b,t,((present_iff b t).mp h).matching⟩
  · rintro ⟨c,T,b,t,k⟩
    exact (present_iff b t).mpr k.graph

end Mettapedia.Combinatorics.WitnessRigidity.Cross
