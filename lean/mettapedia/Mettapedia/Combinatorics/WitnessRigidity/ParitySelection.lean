import Mettapedia.Combinatorics.WitnessRigidity.ParityCapacity

/-!
# Selecting a subspace with enough capacity

Maximize the total capacity captured minus a charge per dimension.
Removing a column decreases the captured capacity by at most one.
In a maximizing subspace all the required codimension inequalities
therefore hold, including after arbitrary sign changes.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {t : ℕ} {V B J : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype B] [Fintype J] {a : B → J → V}

open scoped Classical in
noncomputable def inside (a : B → J → V) (U : Submodule F V) (b : B) :=
  univ.filter (fun j => a b j ∈ U)

omit [Module.Finite F V] [Fintype B] in
@[simp] theorem mem_inside {U : Submodule F V} {b : B} {j : J} :
    j ∈ inside a U b ↔ a b j ∈ U := by simp [inside]

noncomputable def score (a : B → J → V) (U : Submodule F V) :=
  ∑ b, quota #(inside a U b)

omit [Module.Finite F V] in
theorem score_bound (many : t+2 ≤ Fintype.card J) (i : J)
    (gen : Submodule.span F (Set.range fun b => a b i) = ⊤)
    (nz : ∀ b, a b i ≠ 0 → ∀ j, a b j ≠ 0) :
    score a ⊥ + t * finrank F V ≤ score a ⊤ := by
  classical
  let T := univ.filter (fun b => a b i ≠ 0)
  have size : finrank F V ≤ #T := by
    apply enough_columns (a := fun b => a b i)
    rw [eq_top_iff,← gen,Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    by_cases h : a b i = 0
    · dsimp only; rw [h]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left t size) _).trans ?_
  have eq : t * #T = ∑ b, if a b i ≠ 0 then t else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  unfold score
  rw [eq,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have eqT : inside a ⊤ b = univ := by ext; simp
  rw [eqT,card_univ]
  by_cases h : a b i = 0
  · have := card_le_univ (inside a ⊥ b)
    simp [h,quota]; omega
  have eq0 : inside a ⊥ b = ∅ := by ext j; simp [nz b h j]
  simp [eq0,h,quota]; omega

theorem select (pos : 0 < finrank F V)
    (enough : score a ⊥ + t * finrank F V ≤ score a ⊤) :
    ∃ U : Submodule F V, 0 < finrank F U ∧
      ∀ W : Submodule F V, score a W + t * finrank F U ≤ score a U + t * finrank F W := by
  classical
  have := Module.finite_of_finite F (M := V)
  let g (U : Submodule F V) := score a U + t * (finrank F V - finrank F U)
  obtain ⟨U,hu⟩ := Finite.exists_max g
  have ok : ∃ T : Submodule F V, 0 < finrank F T ∧ ∀ W, g W ≤ g T := by
    by_cases z : finrank F U = 0
    · rw [Submodule.finrank_eq_zero.mp z] at hu
      refine ⟨⊤,by simpa using pos,fun W => (hu W).trans ?_⟩
      simpa [g] using enough
    exact ⟨U,Nat.pos_of_ne_zero z,hu⟩
  obtain ⟨T,ht,hm⟩ := ok
  refine ⟨T,ht,fun W => ?_⟩
  have := hm W
  unfold g at this
  have l := Nat.mul_le_mul_left t W.finrank_le
  have r := Nat.mul_le_mul_left t T.finrank_le
  rw [Nat.mul_sub,Nat.mul_sub] at this
  omega

noncomputable def retained (a : B → J → V) (U : Submodule F V)
    (x : B → Masks J) (b : B) (j : inside a U b) : U :=
  spin F ((x b).val j.val) • (⟨a b j.val,mem_inside.mp j.property⟩ : U)

omit [Module.Finite F V] [Fintype B] in
theorem retained_mem (U : Submodule F V) (x : B → Masks J)
    (b : B) (j : inside a U b) (W : Submodule F U) :
    retained a U x b j ∈ W ↔ j.val ∈ inside a (W.map U.subtype) b := by
  let u : U := ⟨a b j.val,mem_inside.mp j.property⟩
  have e : u ∈ W ↔ a b j.val ∈ W.map U.subtype := by
    change u ∈ W ↔ u ∈ (W.map U.subtype).comap U.subtype
    rw [Submodule.comap_map_eq_of_injective U.subtype_injective]
  rw [mem_inside,← e]
  change spin F ((x b).val j.val) • u ∈ W ↔ _
  refine ⟨fun h => ?_,fun h => W.smul_mem _ h⟩
  simpa only [smul_smul,spin_sq,one_smul] using W.smul_mem (spin F ((x b).val j.val)) h

theorem retained_capacity (U : Submodule F V) (x : B → Masks J)
    (best : ∀ W : Submodule F V, score a W + t * finrank F U ≤ score a U + t * finrank F W)
    (W : Submodule F U) :
    t * (finrank F U - finrank F W) ≤ capacity (retained a U x) W := by
  classical
  have le : score a U ≤ score a (W.map U.subtype) + capacity (retained a U x) W := by
    unfold score capacity
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    have part := card_filter_add_card_filter_not (s := univ)
      (fun j : inside a U b => retained a U x b j ∈ W)
    have sub : #{j | retained a U x b j ∈ W} ≤ #(inside a (W.map U.subtype) b) := by
      refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
      intro j hj
      exact (retained_mem U x b j W).mp (mem_filter.mp hj).2
    rw [card_univ,Fintype.card_coe] at part
    rw [Fintype.card_coe]
    have diff (k l m n : ℕ) (h : k+l = m) (g : k ≤ n) :
        quota m ≤ quota n + min (quota m) l := by unfold quota; omega
    exact diff _ _ _ _ part sub
  have := best (W.map U.subtype)
  have := Nat.mul_le_mul_left t (Submodule.finrank_map_le U.subtype W)
  rw [Nat.mul_sub]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
