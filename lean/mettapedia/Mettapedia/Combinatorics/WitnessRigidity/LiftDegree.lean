import Mettapedia.Combinatorics.WitnessRigidity.LiftFour
import Mettapedia.Combinatorics.WitnessRigidity.ObservationEquations

/-!
# Quadratic polar identities and the degree filtration agree

Coordinates are arbitrary linear readings over the ternary field.
In finite dimensions every scalar test with additive polar is a
linear combination of products of at most two such readings.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

open Observation

variable {X J : Type*} [AddCommGroup X] [Module F X] {q : X → F}

def linear (X : Type*) [AddCommGroup X] [Module F X] : Set (X → F) :=
  {u | ∃ l : X →ₗ[F] F, u = l}

omit [Module F X] in
theorem quadratic_law : LinearLaw (K := F) (fun f : X → F => Quadratic f) := by
  constructor
  · intro x y z; simp [polar]
  · intro f g a b x y z
    have af := a x y z
    have bg := b x y z
    simp only [polar] at af bg ⊢
    linear_combination af + bg
  intro t f h x y z
  have a := h x y z
  simp only [polar] at a ⊢
  linear_combination t*a

theorem of_power (h : q ∈ power (linear X) 2) : Quadratic q := by
  apply power_induction quadratic_law _ h
  intro n hn u g
  interval_cases n
  · intro x y z; simp [polar]
  · obtain ⟨L,hL⟩ := g 0
    intro x y z
    simp [polar,hL]
  obtain ⟨L,hL⟩ := g 0
  obtain ⟨M,hM⟩ := g 1
  intro x y z
  simp [polar,Fin.prod_univ_two,hL,hM]
  ring

theorem read (L : X →ₗ[F] F) : (fun x => L x) ∈ power (linear X) 1 :=
  observe ⟨L,rfl⟩

theorem quadratic_power [Module.Finite F X] (h : Quadratic q) :
    q ∈ power (linear X) 2 := by
  classical
  let l (x : X) := q x - q 0 + polar q x x
  have add (x y : X) : l (x+y) = l x + l y := by
    unfold l
    rw [h.left,h,h,symmetric y x]
    have a := triple (polar q x y)
    simp only [polar] at a ⊢
    linear_combination a
  let L : X →ₗ[F] F := ⟨⟨l,add⟩,trit_scale add⟩
  let B := finBasis F X
  have part (x : X) : polar q x x = ∑ i, B.coord i x * h.lin (B i) x := by
    conv_lhs => arg 3; rw [← B.sum_repr x]
    change h.lin x _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,Quadratic.lin_apply,symmetric]
    rfl
  have p := Observation.sum univ (fun i x => B.coord i x * h.lin (B i) x)
    (fun i _ => multiply (read _) (read _))
  have a := (power (linear X) 2).sub_mem
    ((power _ _).add_mem (power_mono (by decide : 1 ≤ 2) (read L)) (constant (q 0))) p
  convert a using 1
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,← part,L,l,LinearMap.coe_mk,AddHom.coe_mk]
  abel

theorem scalar_iff [Module.Finite F X] :
    Quadratic q ↔ q ∈ power (linear X) 2 := ⟨quadratic_power,of_power⟩

omit [Module F X] in
theorem components {u : X → Vec J} :
    Quadratic u ↔ ∀ i, Quadratic (fun x => u x i) := by
  constructor
  · intro a i x y z
    exact congrFun (a x y z) i
  intro a x y z
  exact funext fun i => a i x y z

end Mettapedia.Combinatorics.WitnessRigidity.Lift
