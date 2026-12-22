import Mettapedia.Combinatorics.WitnessRigidity.HoleMask

/-!
# Private readings of signs and private readings of squared differences
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {S : Finset (Cube I)} {r : ℕ}

def Local (S : Finset (Cube I)) (r : ℕ) :=
  ∀ x ∈ S, ∃ L : Probe I r, ∀ y ∈ S, L (sign y - sign x) = 0 → y = x

def Squared (S : Finset (Cube I)) (r : ℕ) :=
  ∀ x ∈ S, ∃ L : Probe I r, ∀ y ∈ S, L (mask (changes x y)) = 0 → y = x

theorem square_changes (x y : Cube I) (i : I) :
    mask (changes x y) i = (sign y i - sign x i)^2 := by
  cases a : x i <;> cases b : y i <;> simp [sign,mask,changes,a,b] <;> decide

theorem oriented (x y : Cube I) :
    orient x (mask (changes x y)) = sign y - sign x := by
  funext i
  change sign x i * mask (changes x y) i = sign y i - sign x i
  cases a : x i <;> cases b : y i <;> simp [sign,mask,changes,a,b] <;> decide

theorem local_iff : Local S r ↔ Squared S r := by
  constructor
  · intro h x t
    obtain ⟨L,ok⟩ := h x t
    refine ⟨L.comp (orient x),fun y a z => ok _ a ?_⟩
    rwa [LinearMap.comp_apply,oriented] at z
  intro h x t
  obtain ⟨L,ok⟩ := h x t
  refine ⟨L.comp (orient x),fun y a z => ok _ a ?_⟩
  rwa [LinearMap.comp_apply,orient_mask] at z

theorem test_value (u : Vec (Fin r)) :
    ∏ j, (1 - u j ^ 2) = if u = 0 then 1 else 0 := by
  by_cases a : u = 0
  · simp [a]
  rw [ite_eq_right a]
  obtain ⟨j,n⟩ := Function.ne_iff.mp a
  exact prod_eq_zero (mem_univ j) ((by decide : ∀ t : F, t ≠ 0 → 1 - t^2 = 0) _ n)

theorem Local.boolean (h : Local S r) : BooleanTests S (2*r) := by
  intro x t
  obtain ⟨L,ok⟩ := h x t
  let v (i : Fin r) : Vec I →ₗ[F] F := (LinearMap.proj i).comp L
  have g := sign_grid.product x v univ
  rw [card_univ,Fintype.card_fin] at g
  let f := fun y => if L (sign y - sign x) = 0 then (1:F) else 0
  have e : f = fun y => ∏ i, (1 - (v i (sign y - sign x))^2) :=
    funext fun y => (test_value (L (sign y - sign x))).symm
  refine ⟨f,e.symm ▸ g,fun y => ?_,fun y a => ?_⟩
  · unfold f
    split <;> simp
  by_cases z : y = x
  · simp [f,z]
  simp only [f,ite_eq_right z,ite_eq_right (mt (ok y a) z)]

theorem Local.bound (h : Local S r) (big : 1 < Fintype.card I)
    (small : 2*r < Fintype.card I) : #S + 2 ≤ 2 ^ Fintype.card I :=
  two big small h.boolean

end Mettapedia.Combinatorics.WitnessRigidity.Hole
