import Mettapedia.Combinatorics.WitnessRigidity.RadoTables
import Mettapedia.Combinatorics.WitnessRigidity.LocusVolume

/-!
# The monomial dimension on a complete ternary grid
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module Locus
variable {I X : Type*} [Fintype I] [DecidableEq I] {p : X → I → F} {b : I → ℕ}

theorem space_eq (p : X → I → F) (b : I → ℕ) (d : ℕ) :
    space p b d = Submodule.span F
      (Set.range ((term p) ∘ (fun i : budget b d => i.val))) := by
  have e : (↑((budget b d).image (term p)) : Set (X → F)) =
      Set.range ((term p) ∘ (fun i : budget b d => i.val)) := by
    ext x
    simp [Set.mem_range]
  rw [space,e]

variable [Fintype X]

theorem complete_span (g : Grid p b) (inj : Function.Injective p) :
    Submodule.span F (Set.range (term p (b := b))) = ⊤ := by
  let : DecidableEq (X → F) := Classical.typeDecidableEq _
  let W := Submodule.span F (Set.range (term p (b := b)))
  have cap (d) : space p b d ≤ W := by
    apply Submodule.span_mono
    intro f h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨_,rfl⟩
  let t (a x : X) := ∏ i, (1 - (p x i - p a i)^2)
  have incl (a) : t a ∈ W :=
    cap _ (g.product a (fun i : I => LinearMap.proj i) univ)
  have e (a x) : t a x = if a = x then 1 else 0 := by
    by_cases q : a = x
    · simp [t,q]
    rw [ite_eq_right q]
    obtain ⟨i,r⟩ := Function.ne_iff.mp (mt (@inj x a) (Ne.symm q))
    exact prod_eq_zero (mem_univ i)
      ((by decide : ∀ u v : F, u ≠ v → 1 - (u-v)^2 = 0) _ _ r)
  apply eq_top_iff.mpr
  intro f _
  have eq : f = ∑ a, f a • t a := by
    funext x
    simp [Finset.sum_apply,e]
  rw [eq]
  exact Submodule.sum_mem _ (fun a _ => W.smul_mem _ (incl a))

theorem grid_rank (g : Grid p b) (inj : Function.Injective p)
    (n : Fintype.card (Index b) = Fintype.card X) (d : ℕ) :
    finrank F (space p b d) = cost b d := by
  have full : LinearIndependent F (term p (b := b)) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Index b) =
      finrank F (Submodule.span F (Set.range (term p (b := b))))
    rw [complete_span g inj,finrank_top,finrank_pi,n]
  have sub := full.comp (fun i : budget b d => i.val) Subtype.val_injective
  rw [space_eq,finrank_span_eq_card sub,Fintype.card_coe]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.Rado
