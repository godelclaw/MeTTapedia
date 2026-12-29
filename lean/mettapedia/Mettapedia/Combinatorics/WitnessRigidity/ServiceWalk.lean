import Mettapedia.Combinatorics.WitnessRigidity.ServiceArrow

/-!
# Simultaneous paths at fixed capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


section
variable {T I : Type*} {R : T → T → Prop} {a b : T}

/-- Directed walks with a specified number of steps. -/
def walk (R : T → T → Prop) : ℕ → T → T → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ c, walk R n a c ∧ R c b

theorem walk_eventually (ha : R a a) (h : Relation.ReflTransGen R a b) :
    ∃ n₀, ∀ n ≥ n₀, walk R n a b := by
  induction h with
  | refl =>
    refine ⟨0,fun n _ => ?_⟩
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨a,ih (Nat.zero_le _),ha⟩
  | tail _ he ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact ⟨_,hm n (by omega),he⟩

theorem walk_joint {S : (I → T) → (I → T) → Prop}
    (hs : ∀ x y, (∀ i, R (x i) (y i)) → S x y)
    {x y : I → T} {n : ℕ} (h : ∀ i, walk R n (x i) (y i)) :
    Relation.ReflTransGen S x y := by
  induction n generalizing y with
  | zero =>
    have he : x = y := funext (fun i => h i)
    subst y
    exact .refl
  | succ n ih =>
    simp only [walk] at h
    choose z hw he using h
    exact .tail (ih hw) (hs z y he)

theorem synchronize [Fintype I] {S : (I → T) → (I → T) → Prop}
    (hs : ∀ x y, (∀ i, R (x i) (y i)) → S x y)
    {x y : I → T} (hw : ∀ i, R (x i) (x i))
    (h : ∀ i, Relation.ReflTransGen R (x i) (y i)) :
    Relation.ReflTransGen S x y := by
  choose m hm using fun i => walk_eventually (hw i) (h i)
  exact walk_joint (n := ∑ i, m i) hs fun i =>
    hm i _ (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i))
end

variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}
variable {P : X → Z → ℚ} {k : ℚ}

theorem Profile.factor_pos (h : Profile d s r w) {n : ℕ} {a : Fin n → Z}
    (ha : 0 < weight n w a) (i : Fin n) : 0 < w (a i) :=
  lt_of_le_of_ne (h.nonneg _) (Ne.symm (prod_ne_zero_iff.mp ha.ne' i (mem_univ _)))

theorem Profile.product_path (h : Profile d s r w) (ha : Allocation d s w P)
    (he : Extends d s d' s') (h' : Profile d' s' r' w') (n : ℕ) (hk : 0 ≤ k) :
    excess (weight n w') k < excess (weight n w) k ↔
      ∃ a b : Fin n → Z, k < weight n w a ∧ weight n w b < k ∧
        ∀ i, Reach P d' s' (a i) (b i) := by
  rw [(h.power n).path (ha.power n) (repeat_extends he n) (h'.power n) hk]
  constructor
  · rintro ⟨a,b,ha₀,hb₀,hr⟩
    refine ⟨a,b,ha₀,hb₀,?_⟩
    clear hb₀
    induction hr with
    | refl => exact fun _ => Relation.ReflTransGen.refl
    | tail _ ht ih => exact fun i => Relation.ReflTransGen.tail (ih i) (ha.steps.mp ht i)
  rintro ⟨a,b,ha₀,hb₀,hr⟩
  exact ⟨a,b,ha₀,hb₀,synchronize (fun _ _ => ha.steps.mpr)
    (fun i => ha.wait he (h.factor_pos (hk.trans_lt ha₀) i)) hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
