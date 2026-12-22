import Mettapedia.Combinatorics.WitnessRigidity.RadoDensity

/-!
# Independent selections with alternative labels
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I J : Type*} {K : Type*} [Field K] {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, FiniteDimensional K (V j)] [Fintype J]

abbrev Fiber (c : I → J) (j : J) := {i : I // c i = j}

def Assign (K : Type*) [Field K] [∀ j, Module K (V j)]
    (A : ∀ j, I → Set (V j)) (c : I → J) :=
  ∀ j, ∃ f : Fiber c j → V j, (∀ i : Fiber c j, f i ∈ A j i.val) ∧ LinearIndependent K f

variable {A : ∀ j, I → Set (V j)}

def joint (A : ∀ j, I → Set (V j)) (i : I) : Set (∀ j, V j) :=
  {u | ∃ j, ∃ v ∈ A j i, u = Pi.single j v}

theorem joint_le (K : Type*) [Field K] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (A : ∀ j, I → Set (V j)) (s : Finset I) :
    ∑ j, size K (A j) s ≤ size K (joint A) s := by
  let L := hull K (joint A) s
  let U := fun j => hull K (A j) s
  have lift (j) : U j ≤ L.comap (LinearMap.single K V j) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,a,b⟩
    exact hull_mem K a (show Pi.single j v ∈ joint A i from ⟨j,v,b,rfl⟩)
  let f : (∀ j, U j) →ₗ[K] (∀ j, V j) :=
    LinearMap.pi (fun j => (U j).subtype.comp (LinearMap.proj j))
  have ok (x) : f x ∈ L := by
    rw [← univ_sum_single (f x)]
    exact Submodule.sum_mem _ (fun j _ => lift j (x j).property)
  have inj : Function.Injective (f.codRestrict L ok) := by
    intro x y e
    exact funext fun j => Subtype.ext (congrFun (congrArg Subtype.val e) j)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at le
  exact le

theorem assign [Fintype I] (h : ∀ s, #s ≤ ∑ j, size K (A j) s) :
    ∃ c, Assign K A c := by
  have e : Enough K (joint A) := fun s => (h s).trans (joint_le K A s)
  obtain ⟨f,m,ind⟩ := independent_iff.mp e
  have a : ∀ i, ∃ j, ∃ v ∈ A j i, f i = Pi.single j v := m
  choose c u using a
  refine ⟨c,fun j => ?_⟩
  have t (i : Fiber c j) : ∃ v ∈ A j i, f i = Pi.single j v := by
    have r := u i
    rw [i.property] at r
    exact r
  choose w hw ew using t
  refine ⟨w,hw,LinearIndependent.of_comp (LinearMap.single K V j) ?_⟩
  have eq : (LinearMap.single K V j) ∘ w = f ∘ (fun i : Fiber c j => i.val) :=
    funext fun i => (ew i).symm
  rw [eq]
  exact ind.comp _ Subtype.val_injective

end Mettapedia.Combinatorics.WitnessRigidity.Rado
