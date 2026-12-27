import Mettapedia.Combinatorics.WitnessRigidity.SchurPairLocal

/-!
# Equality forces separate orthogonality on the zeros of every second pairing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem Orth.ratio (hw : Orth w s A B) (ne : ∀ i ∈ s, w i ≠ 0)
    (e : s.card ≤ dim A s + dim B s) (hv : Orth v s A B) :
    Stable (part A s) (restrict s (v / w)) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [hw.exact ne e]
  apply mem_perp.mpr
  rintro _ ⟨y,hy,rfl⟩
  change tally (restrict s w) univ (restrict s (v/w*x*y)) = 0
  rw [tally_part,mul_assoc,tally_mul]
  refine Eq.trans ?_ (hv x hx y hy)
  refine sum_congr rfl fun i hi => ?_
  rw [Pi.mul_apply,Pi.div_apply,mul_div_cancel₀ _ (ne i hi)]

omit [Fintype I] in
theorem Orth.restrict_mask (h : Orth w s A B) (us : u ⊆ s)
    (stable : Stable (part A s) (restrict s (mask u))) : Orth w u A B := by
  intro x hx y hy
  have r : restrict s (mask u * x) ∈ part A s := stable _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv,eq⟩ := mem_part.mp r
  rw [← tally_mask w _ us,← mul_assoc]
  refine Eq.trans ?_ (h v hv y hy)
  exact sum_congr rfl fun i hi => by
    have e : v i = (mask u * x) i := eq ⟨i,hi⟩
    rw [Pi.mul_apply,Pi.mul_apply v,e]

omit [Fintype I] in
theorem Orth.split (hw : Orth w s A B) (ne : ∀ i ∈ s, w i ≠ 0)
    (e : s.card ≤ dim A s + dim B s) (hv : Orth v s A B) :
    Orth w (s.filter fun i => v i = 0) A B := by
  apply hw.restrict_mask (filter_subset _ _)
  have f := (hw.ratio ne e hv).fiber 0
  have same : restrict s (mask (s.filter fun i => v i = 0)) =
      mask (level (restrict s (v/w)) 0) := by
    funext j
    change mask _ (j : I) = _
    have eq : restrict s (v/w) j = v j / w j := rfl
    simp [mask,mem_level,eq,j.property,div_eq_zero_iff,ne j j.property]
  rwa [same]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
