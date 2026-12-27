import MettapediaFourColor.StraightPoleRimTokens

/-!
# A large vertex pays at most its degree rounded down to an even number
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Fin.NatCast

theorem sum_petals {n : ℕ} (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (cyc : R.IsVertexwiseCyclic) (f : W → ℕ) :
    ∑ y ∈ G.neighborFinset d.fst, f y = ∑ i : Index n, f (petal R d i) := by
  symm
  apply Finset.sum_bij (fun i _ => petal R d i)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (petal_adjacent R d i)
  · exact fun _ _ _ _ e => petal_injective R d cyc deg e
  · intro y h
    obtain ⟨i,e⟩ := WheelNeighborhood.covers R d cyc (n := n + 5) deg
      ((G.mem_neighborFinset _ _).mp h)
    exact ⟨i,Finset.mem_univ _,e⟩
  exact fun _ _ => rfl

attribute [local instance] Classical.propDecidable

def allowance (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if Touch G a then 0 else 2 * (G.degree a / 2)

include geo in
theorem token_upper (cov : Covered G) (free : NoTriangle G) (high : 7 ≤ G.degree v) :
    ∑ y ∈ G.neighborFinset v, tokenAt G v y ≤ allowance G v := by
  by_cases touch : Touch G v
  · simp [tokenAt,allowance,touch]
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree v = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  have edge := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  have near (i) : G.Adj v (z i) := petal_adjacent R d i
  have h := sum_petals (R := R) d deg geo.cyclic (tokenAt G v)
  change ∑ y ∈ G.neighborFinset v, tokenAt G v y = _ at h
  simp only [h,allowance,touch,↓reduceIte,deg]
  apply rim_tokens (fun i => tokenAt G v (z i))
  · exact fun i => adjacent_tokens geo cov free high (near i) (near (i + 1))
      ((edge _ _).mpr (.inl rfl))
  intro i one
  obtain ⟨t,vt,zt,k⟩ := one_has_zero geo cov free high (near i) one
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n + 5) deg vt
  have eq : z j = t := hj
  subst t
  exact ⟨j,(edge _ _).mp zt,k⟩

end
end FourColor.Augment.Local.Straight.Surround
