import Mettapedia.Combinatorics.WitnessRigidity.HoleRectangle
import Mettapedia.Combinatorics.WitnessRigidity.RadoMixed

/-!
# The only missing coefficient one degree below the top
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

def alt : (Cube I → F) →ₗ[F] F where
  toFun f := ∑ x, parity x * f x
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_left_comm (parity _) c,mul_sum]

def delta (a : Cube I) (x : Cube I) : F := if x = a then 1 else 0

theorem alt_delta (x : Cube I) : alt (delta x) = parity x := by simp [alt,delta]

theorem alt_surjective : Function.Surjective (alt (I := I)) := by
  intro u
  let x : Cube I := fun _ => false
  exact ⟨(u / parity x) • delta x,by rw [map_smul,alt_delta,smul_eq_mul,div_mul_cancel₀ _ (parity_ne x)]⟩

variable {d : ℕ}

theorem alt_ker (n : Fintype.card I = d+1) :
    space sign (Bit I) d = LinearMap.ker alt := by
  have le : space sign (Bit I) d ≤ LinearMap.ker alt :=
    fun _ h => LinearMap.mem_ker.mpr (cancel (by omega) h)
  apply Submodule.eq_of_le_of_finrank_le le
  have u := (alt (I := I)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr alt_surjective,finrank_top,finrank_self,finrank_pi,
    show Fintype.card (Cube I) = 2^Fintype.card I by simp [Cube]] at u
  rw [Rado.signs.rank,binary_cost,← n]
  have e := Nat.sum_range_choose (Fintype.card I)
  rw [sum_range_succ,Nat.choose_self] at e
  omega

def PolynomialTests (S : Finset (Cube I)) (d : ℕ) :=
  ∀ x ∈ S, ∃ f ∈ space sign (Bit I) d, ∀ y ∈ S, f y = if y = x then 1 else 0

theorem polynomial_iff (n : Fintype.card I = d+1) (S : Finset (Cube I)) :
    PolynomialTests S d ↔ S ≠ univ := by
  constructor
  · intro a e
    subst S
    let x : Cube I := fun _ => false
    obtain ⟨f,t,r⟩ := a x (mem_univ _)
    have m : f = delta x := funext fun y => r y (mem_univ _)
    rw [alt_ker n,LinearMap.mem_ker,m,alt_delta] at t
    exact parity_ne _ t
  intro a x _
  obtain ⟨y,h⟩ := not_forall.mp (mt eq_univ_of_forall a)
  refine ⟨delta x - (parity x / parity y) • delta y,?_,fun z hz => ?_⟩
  · rw [alt_ker n,LinearMap.mem_ker,map_sub,map_smul,alt_delta,alt_delta,smul_eq_mul,
      div_mul_cancel₀ _ (parity_ne _),sub_self]
  have ne : z ≠ y := by rintro rfl; contradiction
  simp [delta,ne]

end Mettapedia.Combinatorics.WitnessRigidity.Hole
