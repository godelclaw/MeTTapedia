import Mettapedia.Combinatorics.WitnessRigidity.ChoiceSignals
import Mathlib.LinearAlgebra.Prod

/-!
# Separating examples over any finite field

The first pair of maximal kernels has identical counts and opposite
answers to the same future request. The second pair of problems differs
in which changes of side information can accompany a violation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Submodule LinearMap
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem hyperplane {D : Set V} {f : V →ₗ[F] F} {d : V}
    (hd : d ∈ D) (s : Safe D f.ker) : Maximal (Safe D) f.ker := by
  apply (maximal_test s).mpr
  intro v hv
  have n : f v ≠ 0 := mt mem_ker.mpr hv
  have t : f d ≠ 0 := mt mem_ker.mpr (s d hd)
  refine ⟨f d / f v,div_ne_zero t n,d - (f d / f v) • v,mem_ker.mpr ?_,by simpa⟩
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]

namespace Control
variable (F : Type*) [Field F]

def diag : Set (F × F) := {(1,1)}

theorem left : Maximal (Safe (diag F)) (LinearMap.fst F F F).ker := by
  apply hyperplane (d := (1,1)) (by simp [diag])
  rintro _ (rfl : _ = _) h
  exact one_ne_zero (show (1 : F) = 0 from mem_ker.mp h)

theorem right : Maximal (Safe (diag F)) (LinearMap.snd F F F).ker := by
  apply hyperplane (d := (1,1)) (by simp [diag])
  rintro _ (rfl : _ = _) h
  exact one_ne_zero (show (1 : F) = 0 from mem_ker.mp h)

theorem conflict :
    let A := (LinearMap.fst F F F).ker
    let B := (LinearMap.snd F F F).ker
    Safe (diag F) (A ⊔ A) ∧ ¬ Safe (diag F) (B ⊔ A) := by
  dsimp only
  rw [sup_idem]
  refine ⟨(left F).1,fun h => h (1,1) rfl ?_⟩
  exact mem_sup.mpr ⟨(1,0),mem_ker.mpr rfl,(0,1),mem_ker.mpr rfl,by simp⟩

local instance [Finite F] : Finite (Submodule F (F × F)) := Finite.of_injective
  (fun U : Submodule F (F × F) => (U : Set (F × F))) SetLike.coe_injective

theorem equal_counts [Finite F] :
    let A := (LinearMap.fst F F F).ker
    let B := (LinearMap.snd F F F).ker
    count (Safe (diag F)) A = count (Safe (diag F)) B ∧
      close (diag F) A ≠ close (diag F) B := by
  exact ⟨(count_maximal (left F)).trans (count_maximal (right F)).symm,
    fun e => (conflict F).2 ((canonical.mp e _).mp (conflict F).1)⟩

/-- Either receiver knows the other's coordinate. -/
def axes : Set (F × F) := {v | (v.1 = 0 ∧ v.2 ≠ 0) ∨ (v.2 = 0 ∧ v.1 ≠ 0)}

def broadcast := LinearMap.fst F F F + LinearMap.snd F F F

theorem exchange : Maximal (Safe (axes F)) (broadcast F).ker := by
  apply hyperplane (d := (0,1)) (by simp [axes])
  rintro ⟨x,y⟩ h m
  have e : x + y = 0 := mem_ker.mp m
  rcases h with ⟨h,n⟩ | ⟨h,n⟩
  · exact n (by simpa [show x = 0 from h] using e)
  · exact n (by simpa [show y = 0 from h] using e)

variable [Finite F]

theorem coupled :
    (Set.range (broadcast F)).ncard = Nat.card F ∧
    ∀ K : Submodule F (F × F), Safe (axes F) K →
      Nat.card F ≤ (Set.range (view K id)).ncard := by
  constructor
  · have s : Function.Surjective (broadcast F) := fun x => ⟨(x,0),by simp [broadcast]⟩
    rw [Set.range_eq_univ.mpr s,Set.ncard_univ]
  · intro K h
    let f (x : F) := view K id (x,0)
    have inj : Function.Injective f := by
      intro x y he
      by_contra n
      exact h (id (x,0) - id (y,0)) (.inr ⟨sub_self _,sub_ne_zero.mpr n⟩) (view_eq.mp he)
    rw [← Set.ncard_range_of_injective inj]
    exact Set.ncard_le_ncard (by rintro _ ⟨x,rfl⟩; exact ⟨(x,0),rfl⟩)

omit [Finite F] in
/-- Without either piece of side information every nonzero change is forbidden. -/
theorem separate (K : Submodule F (F × F)) (s : Safe {v | v ≠ 0} K) :
    (Set.range (view K id)).ncard = Nat.card F * Nat.card F := by
  have inj : Function.Injective (view K id) := by
    intro x y h
    exact sub_eq_zero.mp (Classical.byContradiction fun n => s _ n (view_eq.mp h))
  rw [Set.ncard_range_of_injective inj,Nat.card_prod]

end Control
end Mettapedia.Combinatorics.WitnessRigidity.Choice
