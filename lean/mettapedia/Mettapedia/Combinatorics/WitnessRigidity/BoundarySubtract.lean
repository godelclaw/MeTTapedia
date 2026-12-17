import Mettapedia.Combinatorics.WitnessRigidity.BoundaryForce

/-!
# Subtracting the completed cube

If the original weight is strictly between one and two cubes,
the remainder fits in one cube plus a point. The gap then forces
another minimum cube through the deleted point.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


open LayerClosure

theorem agrees_off (p : Pivot f Y) (one : ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card = 1)
    (live : completion f Y x ≠ 0) (ne : x ≠ chart f Y ∅) :
    f x = completion f Y x := by
  obtain ⟨z,_,rfl⟩ := (transfer_ne (chart_inj p).injOn x).mp live
  have t : z ≠ ∅ := fun eq => ne (by rw [eq])
  rw [complete_hit p,chart_phase p (one _ (embed_subset Y z) (by simpa [embed] using t))]

omit [DecidableEq ι] in
theorem subtract_size
    (e : ∀ x, g x ≠ 0 → x ≠ y → f x = g x) :
    weight (f-g) + weight g ≤ weight f + 2 := by
  classical
  have o (u : Finset ι → F) : weight u = ∑ x, if u x ≠ 0 then 1 else 0 := by
    rw [← sum_filter]
    simp [weight]
  have z : (2:ℕ) = ∑ x : Finset ι, if x = y then 2 else 0 := by simp
  rw [o,o,o,z,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases a : x = y
  · simp only [ite_eq_left a]; split_ifs <;> omega
  by_cases b : g x = 0
  · simp [b,a]
  simp [a,b,e x b a]

theorem remainder (p : Pivot f Y) (big : 4 < 2^Y.card)
    (one : ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card = 1)
    (lo : 2^Y.card < weight f) (hi : weight f < 2 * 2^Y.card) :
    Vanishes (f - completion f Y) Y.card ∧ weight (f - completion f Y) = 2^Y.card ∧
    f (chart f Y ∅) ≠ completion f Y (chart f Y ∅) := by
  let g := completion f Y
  have size := complete_size p
  have act : 0 < weight (f-g) := by
    by_contra v
    have e : f = g := by
      funext x
      exact sub_eq_zero.mp (not_ne_iff.mp fun t => v (weight_pos.mpr ⟨x,t⟩))
    rw [e] at lo
    exact lo.ne size.symm
  have o : Vanishes (f-g) Y.card := p.lower.sub (complete_order p big one)
  have w := subtract_size (f := f) (g := g) (y := chart f Y ∅)
    (fun _ => agrees_off p one)
  have q : weight (f-g) = 2^Y.card := by
    rcases o.gap.resolve_left act.ne' with a | b
    · exact a
    unfold g at *
    omega
  refine ⟨o,q,fun h => ?_⟩
  have a : ∀ x, g x ≠ 0 → f x = g x := by
    intro x e
    by_cases v : x = chart f Y ∅
    · exact v.symm ▸ h
    exact agrees_off p one e v
  have join : weight (f-g) + weight g ≤ weight f := by
    let A := univ.filter (fun x => (f-g) x ≠ 0)
    let B := univ.filter (fun x => g x ≠ 0)
    have dis : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      exact (mem_filter.mp hx).2 (sub_eq_zero.mpr (a x (mem_filter.mp hy).2))
    change A.card + B.card ≤ _
    rw [← card_union_of_disjoint dis]
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases z : g x = 0
    · have h' := (mem_filter.mp ((mem_union.mp hx).resolve_right (fun k => (mem_filter.mp k).2 z))).2
      simpa [z] using h'
    exact (a x z).trans_ne z
  unfold g at *
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
