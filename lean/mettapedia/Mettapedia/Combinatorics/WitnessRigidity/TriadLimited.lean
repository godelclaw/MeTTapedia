import Mettapedia.Combinatorics.WitnessRigidity.TriadIsolate

/-!
# Only the output dimension on the selected sums matters
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y}
variable {I : Type*} [DecidableEq I]

omit [Module F X] [Module F Y] in
theorem compose {V : Type*} [AddCommGroup V] {T : Y → V} (h : Quadratic q)
    (a : ∀ x y, T (x+y) = T x + T y) : Quadratic (fun x => T (q x)) := by
  let t : Y →+ V := AddMonoidHom.mk' T a
  intro u v w
  have e := congrArg t (h u v w)
  simp only [polar,map_add,map_sub] at e
  exact e

theorem sum_mem (h : Quadratic q) (z : q 0 = 0)
    (v : I → X) (U : Submodule F Y) (base : ∀ i, q (v i) ∈ U)
    (edge : ∀ i j, i ≠ j → polar q (v i) (v j) ∈ U) (s : Finset I) : q (pick v s) ∈ U := by
  induction s using Finset.induction_on with
  | empty => simp [pick,z]
  | @insert i s ne ih =>
    rw [show pick v (insert i s) = v i + pick v s from sum_insert ne,sum_value z]
    apply U.add_mem (U.add_mem (base i) ih)
    change h.lin (v i) (∑ j ∈ s, v j) ∈ U
    rw [map_sum]
    exact U.sum_mem fun j hj => edge i j (fun eq => ne (eq.symm ▸ hj))

variable [Fintype I] [Module.Finite F X] [Module.Finite F Y]

theorem limited (h : Quadratic q) (z : q 0 = 0)
    (v : I → X) (U : Submodule F Y) (base : ∀ i, q (v i) ∈ U)
    (edge : ∀ i j, i ≠ j → polar q (v i) (v j) ∈ U)
    (iso : ∀ s, q (pick v s) = 0 → s = ∅) : Fintype.card I ≤ finrank F U * 4 := by
  let B := (finBasis F U).equivFun
  obtain ⟨L,e⟩ := B.toLinearMap.exists_extend
  have det (y : Y) (a : y ∈ U) (b : L y = 0) : y = 0 := by
    let x : U := ⟨y,a⟩
    have t : B x = 0 := by
      change B.toLinearMap x = 0
      rw [← e]; exact b
    exact congrArg Subtype.val (B.map_eq_zero_iff.mp t)
  have p := origin_cost v (g := fun x => L (q x)) (compose h (map_add L))
    (by simp [z]) (fun s a => iso s (det _ (sum_mem h z v U base edge s) a))
  simpa using p

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
