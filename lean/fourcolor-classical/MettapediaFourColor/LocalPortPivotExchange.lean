import MettapediaFourColor.LocalPortPivotRead

/-!
# Cancelling a charge with one real exchange

Group the assignments by everything except the pivot vertex.
At most one assignment in each fibre has negative charge. Any
alternative value permitted by the neighbours balances it. A
charge can remain only at a completely constrained pivot.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable
open Nine.Pivot

theorem fibre_balance {A B : Type} (s : Finset A)
    (base : A → B) (v : A → ℤ)
    (unique : ∀ x y, base x = base y → v x < 0 → v y < 0 → x = y)
    (pay : ∀ x ∈ s, v x < 0 → ∃ y ∈ s, base y = base x ∧ -v x ≤ v y) :
    0 ≤ ∑ x ∈ s, v x := by
  classical
  have maps (i) (hi : i ∈ s) : base i ∈ s.image base := Finset.mem_image_of_mem base hi
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_nonneg fun b _ => ?_
  by_cases neg : ∃ x ∈ s, base x = b ∧ v x < 0
  · obtain ⟨x,hx,rfl,h⟩ := neg
    obtain ⟨y,hy,e,t⟩ := pay x hx h
    have ne : x ≠ y := by rintro rfl; omega
    have pos : 0 ≤ ∑ z ∈ ({x,y} : Finset A), v z := by
      rw [Finset.sum_pair ne]
      omega
    refine pos.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hx,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hy,e⟩
    · intro z hz out
      exact le_of_not_gt fun bad =>
        out (Finset.mem_insert.mpr (.inl (unique z x (Finset.mem_filter.mp hz).2 bad h)))
  · refine Finset.sum_nonneg fun x hx => le_of_not_gt fun h => ?_
    exact neg ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,h⟩

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {v : W}

/-- Single-vertex obstruction in the actual exterior. -/
def Fixed (H : SimpleGraph W) (v : W) (p : W → Ink) : Prop :=
  ∀ a, a ≠ p v → ∃ j, H.Adj v j ∧ p j = a

variable [DecidableEq W]

theorem spare (free : ¬Fixed H v p) :
    ∃ a, a ≠ p v ∧ Vertex.Route H p (Function.update p v a) := by
  unfold Fixed at free
  push Not at free
  obtain ⟨a,ne,avoid⟩ := free
  have nz : p v + a ≠ 0 := fun t => ne ((ink_zero _ _).mp t).symm
  refine ⟨a,ne,.single ⟨p v + a,nz,v,?_⟩⟩
  have alone {j} (l : (Vertex.chains H p (p v + a)).Reachable v j) : v = j := by
    rw [reachable_iff_reflTransGen] at l
    induction l with
    | refl => rfl
    | tail _ e ih =>
      rw [← ih] at e
      exact (avoid _ e.1 (add_left_cancel e.2)).elim
  funext j
  by_cases e : j = v
  · subst j
    rw [Function.update_self,Vertex.flip,ite_eq_left Reachable.rfl]
    exact (show ∀ x y : Ink, y = x + (x+y) by decide +kernel) _ _
  rw [Function.update_of_ne e,Vertex.flip,ite_eq_right (fun l => e (alone l).symm)]

variable {z : Fin 9 → W}

def base (v : W) (p : W → Ink) := Function.update p v 0

def reading (z : Fin 9 → W) (p : W → Ink) : Nine.Rim := relative (p ∘ z)

theorem base_eq (eq : base v p = base v q) {i : W} (ne : i ≠ v) : p i = q i := by
  simpa only [base,Function.update_of_ne ne] using congrFun eq i

theorem same_ask (inj : Function.Injective z) (eq : base (z 5) p = base (z 5) q) :
    ask (reading z p) = ask (reading z q) := by
  have same (i : Fin 9) (ne : i ≠ 5) : reading z p i = reading z q i := by
    simp only [reading, relative, Function.comp_apply,
      base_eq eq (inj.ne ne), base_eq eq (inj.ne (show (0:Fin 9) ≠ 5 by decide))]
  unfold ask
  congr 1 <;> apply same <;> decide

theorem picked {w : Nine.Rim} (neg : charge w < 0) : w 5 = (ask w).2 := by
  by_contra h
  rw [charge,ite_eq_right h] at neg
  omega

theorem one_choice (inj : Function.Injective z) (eq : base (z 5) p = base (z 5) q)
    (a : charge (reading z p) < 0) (b : charge (reading z q) < 0) : p = q := by
  have e := (picked a).trans ((congrArg Prod.snd (same_ask inj eq)).trans (picked b).symm)
  simp only [reading,relative,Function.comp_apply,
    base_eq eq (inj.ne (show (0:Fin 9) ≠ 5 by decide))] at e
  funext i
  by_cases f : i = z 5
  · exact f ▸ add_right_cancel e
  · exact base_eq eq f

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
