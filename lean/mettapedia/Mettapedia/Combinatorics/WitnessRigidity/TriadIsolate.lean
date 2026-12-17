import Mettapedia.Combinatorics.WitnessRigidity.LiftPairBound
import Mettapedia.Combinatorics.WitnessRigidity.LiftDegree
import Mettapedia.Combinatorics.WitnessRigidity.ObservationBits

/-!
# A quadratic system isolating the empty subset

To distinguish zero from every nonempty sum of a family of vectors,
each scalar ternary quadratic contributes at most four units of degree.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

open Observation
variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y}
variable {I : Type*} [DecidableEq I] [Fintype I]

def pick (v : I → X) (s : Finset I) := ∑ i ∈ s, v i

theorem scalar_cost (v : I → X) {f : X → F} (h : Quadratic f) [Module.Finite F X] :
    (fun s => f (pick v s)) ∈ power (bits F id) 2 := by
  apply pullback (e := 1) (d := 2) (V := linear X) _ _ (quadratic_power h)
  rintro _ ⟨L,rfl⟩
  have eq (s : Finset I) : L (pick v s) = ∑ i, L (v i) * bit F i s := by
    simp [pick,bit,map_sum]
  simp_rw [eq]
  exact Observation.sum _ _ fun i _ =>
    (power _ _).smul_mem (L (v i)) (read_bit _ id i)

theorem origin_cost {J : Type*} [Fintype J] [Module.Finite F X] (v : I → X)
    {g : X → Vec J} (h : Quadratic g) (zero : g 0 = 0)
    (iso : ∀ s, g (pick v s) = 0 → s = ∅) : Fintype.card I ≤ Fintype.card J * 4 := by
  classical
  let a (j : J) (s : Finset I) := g (pick v s) j
  let chi (j : J) (s : Finset I) := 1-a j s*a j s
  have d (j : J) : chi j ∈ power (bits F id) 4 := by
    have e : a j ∈ power (bits F id) 2 := scalar_cost v (components.mp h j)
    have u := multiply e e
    have w : (fun _ : Finset I => (1 : F)) ∈ power (bits F id) 4 := constant 1
    have t := (power (bits F (id : Finset I → _)) 4).sub_mem w u
    exact t
  have w := product univ chi (fun _ => 4) (fun j _ => d j)
  by_contra! less
  have z := (power_id.mp w) univ (by simpa using less)
  rw [sum_eq_single ∅] at z
  · simp [chi,a,pick,zero] at z
  · intro s _ ne
    have f : ∃ j, a j s ≠ 0 := by
      by_contra! p
      exact ne (iso s (funext p))
    obtain ⟨j,e⟩ := f
    have eq : chi j s = 0 := (show ∀ x : F, x ≠ 0 → 1-x*x = 0 by decide) _ e
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) eq)
  simp

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
