import Mettapedia.Combinatorics.WitnessRigidity.VertexLiftProjection

/-!
# A small weight on triangles, squares and the complete graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

def wins (h : U) (v : V) (x : E) (y : Column) := bad h v (read x y) = true

def cost (t : E) (r : U) : ℤ :=
  if t = (7,7) then
    if r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 then 4 else -1
  else if t = (3,3) ∨ t = (5,5) ∨ t = (6,6) then
    if r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 then 4 else -2
  else 2 * weight t r

def points (h : U) (x : E) (y : Column) := cost y.1 (total h (read x y))

theorem budget : (∑ t : E, ∑ r : U, cost t r) = 52 := by
  rw [Fintype.sum_prod_type]
  simp_rw [eight]
  decide +kernel

theorem change (h : U) (t : E) (q : U) (x : E) :
    (∑ p : U, points h x (t,(p,q))) = ∑ r, cost t r := by
  let k := h ^^^ ((x.1 &&& t.1) ^^^ bd (q ^^^ (x.2 &&& t.2)))
  have inv : ∀ a b : U, (a ^^^ b) ^^^ b = a := by decide +kernel
  let e : U ≃ U := ⟨fun p => p ^^^ k,fun p => p ^^^ k,fun p => inv p k,fun p => inv p k⟩
  apply Fintype.sum_equiv e
  intro p
  apply congrArg (cost t)
  exact (show ∀ a b c d : U, a ^^^ ((b ^^^ c) ^^^ d) = b ^^^ (a ^^^ (c ^^^ d)) by
    decide +kernel) h p (x.1 &&& t.1) (bd (q ^^^ (x.2 &&& t.2)))

theorem per_row (h : U) (x : E) : ∑ y, points h x y = 416 := by
  rw [Fintype.sum_prod_type]
  have e (t : E) : (∑ b : E, points h x (t,b)) = 8 * ∑ r, cost t r := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp_rw [change]
    simp [U]
  simp_rw [e,← mul_sum,budget]
  norm_num

theorem full (h : U) : mass (points h) univ univ = 26624 := by
  rw [mass,sum_comm]
  simp_rw [per_row]
  simp [E,U]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
