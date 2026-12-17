import Mettapedia.Combinatorics.WitnessRigidity.LiftDegree
import Mettapedia.Combinatorics.WitnessRigidity.PrioritySharp

/-!
# Exact compatibility of prescribed lifts

Fix an arbitrary family of scalar tests closed under linear combinations.
Prescribed lifts can coexist in one sound system exactly when their
closure contains no forbidden lift. The number of equations needed is
bounded by the rank difference on the prescribed and forbidden sets.
Extra allowed lifts need not be distinguished.
-/

open Module Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

open Priority Observation

variable {X J K : Type*} [Field K] {V : Submodule K (X → K)}
  {A E : Set X} {x : X}

def forced (V : Submodule K (X → K)) (E : Set X) : Set X :=
  {x | ∀ f ∈ V, (∀ y ∈ E, f y = 0) → f x = 0}

theorem contains (V : Submodule K (X → K)) (E : Set X) : E ⊆ forced V E :=
  fun _ h _ _ g => g _ h

theorem monotone (u : A ⊆ E) : forced V A ⊆ forced V E :=
  fun _ h f hf g => h f hf fun y b => g y (u b)

theorem compatible (h : forced V E ⊆ A) : ClosedOn V (E ∪ Aᶜ) E := by
  refine ⟨Set.subset_union_left,fun y hy g => ?_⟩
  exact hy.resolve_right fun b => b (h g)

theorem forced_iff [Module.Finite K V] :
    forced V E ⊆ A ↔
      ∃ (r : ℕ) (u : X → Fin r → K),
      r + rankOn V E = rankOn V (E ∪ Aᶜ) ∧ (∀ i, (fun x => u x i) ∈ V) ∧
      (∀ y ∈ E, u y = 0) ∧ ∀ x, u x = 0 → x ∈ A := by
  constructor
  · intro h
    obtain ⟨r,v,_,eq,t,_,_,ok⟩ := (compatible h).private_eqs
    refine ⟨r,fun x i => v i x,eq,t,fun y hy => funext (fun i => ((ok _).mp hy).2 i),?_⟩
    intro x g
    by_contra b
    exact b (h (contains _ _ ((ok x).mpr ⟨Or.inr b,fun i => congrFun g i⟩)))
  rintro ⟨r,u,_,read,zero,yes⟩ x hx
  exact yes x (funext fun i => hx _ (read i) (fun y hy => congrFun (zero y hy) i))

theorem dependency {B : Type*} [Fintype B] (y : B → X) (m : B → K)
    (live : ∀ i, y i ∈ E) (agree : ∀ f ∈ V, f x = ∑ i, m i * f (y i)) :
    x ∈ forced V E := by
  intro f h vanish
  rw [agree f h]
  exact sum_eq_zero fun i _ => by rw [vanish _ (live i),mul_zero]

variable [AddCommGroup X] [Module F X] [Fintype X] [Module.Finite F X]

theorem quadratic_rank (X : Type*) [AddCommGroup X] [Module F X] [Fintype X] [Module.Finite F X] :
    finrank F (power (linear X) 2) ≤ (finrank F X + 1)^2 := by
  classical
  let B := finBasis F X
  let J := Fin (finrank F X)
  let coord : Option J → X → F
    | none => fun _ => 1
    | some i => B.coord i
  let m (i : Option J × Option J) := coord i.1 * coord i.2
  let U := Submodule.span F (Set.range m)
  have hc : coord none = 1 := rfl
  have gen (i j) : coord i * coord j ∈ U := Submodule.subset_span ⟨(i,j),rfl⟩
  have act (l : X →ₗ[F] F) (z : X → F)
      (g : ∀ i, coord (some i) * z ∈ U) : (l : X → F)*z ∈ U := by
    have e : (l : X → F)*z = ∑ i, l (B i) • (coord (some i) * z) := by
      ext x
      have u := congrArg l (B.sum_repr x)
      simp only [map_sum,map_smul,smul_eq_mul] at u
      simp only [Finset.sum_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,coord]
      rw [← u,sum_mul]
      exact sum_congr rfl fun i _ => by change B.coord i x * l (B i) * z x = _; ring
    exact e.symm ▸ U.sum_mem fun i _ => U.smul_mem _ (g i)
  have sub : power (linear X) 2 ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,f,hf,rfl⟩
    interval_cases n
    · simpa [hc,Pi.one_def] using (show (1 : X → F) ∈ U by simpa [hc] using gen none none)
    · obtain ⟨l,e⟩ := hf 0
      simpa [e,hc] using act l (coord none) (fun j => gen (some j) none)
    obtain ⟨l,e⟩ := hf 0
    obtain ⟨s,a⟩ := hf 1
    simp only [Fin.prod_univ_two,e,a]
    apply act l
    intro i
    rw [mul_comm]
    exact act s _ fun j => gen (some j) (some i)
  apply (Submodule.finrank_mono sub).trans
  exact (finrank_range_le_card m).trans (by simp [pow_two,J])

theorem quadratic_iff :
    forced (power (linear X) 2) E ⊆ A ↔
      ∃ (r : ℕ) (u : X → Vec (Fin r)), r ≤ (finrank F X + 1)^2 ∧ Quadratic u ∧
        (∀ y ∈ E, u y = 0) ∧ ∀ x, u x = 0 → x ∈ A := by
  constructor
  · intro h
    obtain ⟨r,u,sz,read,g,t⟩ := forced_iff.mp h
    refine ⟨r,u,?_,components.mpr (fun i => of_power (read i)),g,t⟩
    exact (Nat.le.intro sz).trans (rankOn_le.trans (quadratic_rank _))
  rintro ⟨r,u,_,a,g,t⟩ x hx
  exact t x (funext fun i => hx _ (quadratic_power (components.mp a i))
    fun y hy => congrFun (g y hy) i)

end Mettapedia.Combinatorics.WitnessRigidity.Lift
