import Mathlib.Data.Nat.Log
import Mettapedia.Combinatorics.WitnessRigidity.PriorityMaximum

/-!
# Binary columns common to all characteristics

Orient each column to be zero at one reference assignment.
Include the all-zero column. Inserting a row can at most double
the number of different columns. A split provides a new equation
over every field at once.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {a x y : Finset J}
  {D E : Set (Finset J)} {i j : Option J}

def symbol (i : Option J) (x : Finset J) : Bool :=
  match i with
  | none => false
  | some t => decide (t ∈ x)

def oriented (a : Finset J) (i : Option J) (x : Finset J) : Bool :=
  xor (symbol i a) (symbol i x)

def column (a : Finset J) (D : Set (Finset J)) (i : Option J) : D → Bool :=
  fun x => oriented a i x

noncomputable def columns (a : Finset J) (D : Set (Finset J)) := by
  classical
  exact univ.image (column a D)

noncomputable def levels (a : Finset J) (D : Set (Finset J)) :=
  Nat.clog 2 (columns a D).card

omit [Fintype J] in
theorem oriented_linear (K : Type*) [Field K] (a : Finset J) (i : Option J) :
    LinearForm (fun x => if oriented a i x then (1:K) else 0) := by
  cases i with
  | none => exact LinearForm.const _
  | some t =>
    by_cases h : t ∈ a
    · have eq (x) : (if oriented a (some t) x then (1:K) else 0) = 1 - bit K t x := by
        by_cases k : t ∈ x <;> simp [oriented,symbol,h,k,bit]
      simp_rw [eq]
      exact (LinearForm.const _).sub (LinearForm.bit _ _)
    simp only [oriented,symbol,h,decide_false,Bool.false_xor,decide_eq_true_eq]
    exact LinearForm.bit K t

theorem mem_columns {g : D → Bool} : g ∈ columns a D ↔ ∃ i, column a D i = g := by
  classical
  simp [columns]

theorem columns_card (h : Function.Injective (column a D)) :
    (columns a D).card = Fintype.card J + 1 := by
  classical
  unfold columns
  rw [card_image_of_injective _ h,card_univ,Fintype.card_option]

theorem levels_singleton (a : Finset J) : levels a {a} = 0 := by
  classical
  have eq : columns a {a} = {column a {a} none} := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := mem_columns.mp hz
      apply mem_singleton.mpr
      funext t
      obtain ⟨t,ht⟩ := t
      change t = a at ht
      subst t
      simp [column,oriented]
    intro hz
    exact mem_columns.mpr ⟨none,(mem_singleton.mp hz).symm⟩
  simp [levels,eq]

theorem levels_univ (a : Finset J) :
    levels a Set.univ = Nat.clog 2 (Fintype.card J + 1) := by
  classical
  have inj : Function.Injective (column a Set.univ) := by
    intro i j e
    have eq (x : Finset J) : oriented a i x = oriented a j x :=
      congrFun e ⟨x,Set.mem_univ _⟩
    have u : symbol i a = symbol j a := by
      have empty (t : Option J) : symbol t ∅ = false := by cases t <;> simp [symbol]
      simpa only [oriented,empty,Bool.xor_false] using eq ∅
    have same (x : Finset J) : symbol i x = symbol j x := by
      specialize eq x
      simp only [oriented,u] at eq
      cases h : symbol j a <;> simpa [h] using eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some t => simpa [symbol] using same {t}
    | some t =>
      cases j with
      | none => simpa [symbol] using same {t}
      | some s => simpa [symbol,eq_comm] using same {t}
  rw [levels,columns_card inj]

theorem double_columns (a x : Finset J) (D : Set (Finset J)) :
    (columns a (insert x D)).card ≤ (columns a D).card * 2 := by
  let f (z : ↥(insert x D : Set (Finset J)) → Bool) : (D → Bool) × Bool :=
    (fun t => z ⟨t,Or.inr t.property⟩,z ⟨x,Or.inl rfl⟩)
  have inj : Function.Injective f := by
    intro g h e
    funext y
    rcases y with ⟨y,rfl|hy⟩
    · exact congrArg Prod.snd e
    exact congrFun (congrArg Prod.fst e) ⟨y,hy⟩
  have sm : (columns a (insert x D)).card ≤
      ((columns a D) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f _ inj.injOn
    intro z hz
    obtain ⟨i,rfl⟩ := mem_columns.mp hz
    exact mem_product.mpr ⟨mem_columns.mpr ⟨i,rfl⟩,mem_univ _⟩
  simpa using sm

theorem levels_insert (a x : Finset J) (D : Set (Finset J)) :
    levels a (insert x D) ≤ levels a D + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  exact (double_columns a x D).trans
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem split_columns (h : levels a D < levels a (insert x D)) :
    ∃ i j, column a D i = column a D j ∧ oriented a i x ≠ oriented a j x := by
  by_contra! same
  let r (z : ↥(insert x D : Set (Finset J)) → Bool) : D → Bool :=
    fun t => z ⟨t,Or.inr t.property⟩
  apply h.not_ge
  apply Nat.clog_mono_right
  apply card_le_card_of_injOn r
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_columns.mp hz
    exact mem_columns.mpr ⟨i,rfl⟩
  intro u hu v hv e
  obtain ⟨i,rfl⟩ := mem_columns.mp hu
  obtain ⟨j,rfl⟩ := mem_columns.mp hv
  funext t
  rcases t with ⟨t,rfl|ht⟩
  · exact same i j e
  exact congrFun e ⟨t,ht⟩

def Separates (K : Type*) [Field K] (D : Set (Finset J)) (x : Finset J) :=
  ∃ L : Finset J → K, LinearForm L ∧ L x ≠ 0 ∧ ∀ y ∈ D, L y = 0

theorem split_separates (K : Type*) [Field K] (h : levels a D < levels a (insert x D)) :
    Separates K D x := by
  obtain ⟨i,j,e,ne⟩ := split_columns h
  refine ⟨_,(oriented_linear K a i).sub (oriented_linear K a j),?_,?_⟩
  · cases u : oriented a i x <;> cases v : oriented a j x <;> simp_all
  intro y hy
  have eq : oriented a i y = oriented a j y := congrFun e ⟨y,hy⟩
  simp [eq]

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
