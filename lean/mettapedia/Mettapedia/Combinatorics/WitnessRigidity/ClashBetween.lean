import Mettapedia.Combinatorics.WitnessRigidity.ClashRegular

/-!
# Covering both sign slices forces a large middle row
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

def Midpoint (T : Vec I × Z → Y) (x u : Vec I) : Prop :=
  ∀ z w, T (x+u,z) + T (x-u,z) - (T (x+u,w) + T (x-u,w)) = -(T (x,z) - T (x,w))

theorem midpoint [AddCommGroup Z] [Module F Z] (t : Quadratic T) (x u : Vec I) : Midpoint T x u := by
  intro z w
  have g (a : Z) := t.neg (x,a) (u,0)
  have f := g z
  have h := g w
  simp only [polar,Prod.neg_mk,neg_zero,Prod.mk_add_mk,add_zero] at f h
  simp only [sub_eq_add_neg]
  linear_combination (norm := abel) f - h + triple (T (x,z)) - triple (T (x,w))

theorem endpoints (x : Vec I) : ∃ u, Signs (x+u) ∧ Signs (x-u) := by
  refine ⟨fun i => if x i = 0 then 1 else 0,fun i => ?_,fun i => ?_⟩ <;>
    by_cases v : x i = 0 <;> simp [v]

theorem between [Fintype I] [DecidableEq I] [Fintype Z] (p : Quadratic P)
    (s : ∀ x y, (∃ z, P (x,y) = T (x,z)) ↔ Valid x y)
    (x b u : Vec I) (t : Midpoint T x u) (a : Signs (x+u)) (d : Signs (x-u))
    [Fintype {v : Vec I // Valid x v}] (inj : Regular P x b)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card (Vec I)) :
    Fintype.card Z ≤ Fintype.card {v : Vec I // Valid x v} := by
  classical
  obtain ⟨z₀,g⟩ := (s x 0).mpr (by simp [Valid])
  let U (z : Z) := T (x+u,z) - P (x+u,b)
  let V (z : Z) := T (x-u,z) - P (x-u,b)
  apply price (U := U) (V := V) (L := gradient p u) (relative_quad p x b)
    (by simp [relative]) inj.injective _ _ n z₀ (-b) (fun z => T (x,z)) _
    (fun v : {v : Vec I // Valid x v} => P (x,v))
  · intro z v e
    simp only [relative,add_neg_cancel,sub_sub_sub_cancel_right,← g,sub_left_inj] at e
    exact ⟨⟨b+v,(s x _).mp ⟨z,e⟩⟩,e⟩
  · intro y
    obtain ⟨z,h⟩ := (s (x+u) (b+y)).mpr (signs_valid a _)
    exact ⟨z,by rw [relative_add,relative,h]⟩
  · intro y
    obtain ⟨z,h⟩ := (s (x-u) (b+y)).mpr (signs_valid d _)
    exact ⟨z,by rw [relative_sub,relative,h]⟩
  · intro z
    unfold U V
    linear_combination (norm := abel) t z z₀

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
