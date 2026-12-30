import Mettapedia.Combinatorics.WitnessRigidity.TriggerSingleton

/-!
# A mixed suffix cannot lose both nonneutral lifts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

theorem pos_cross (E F : Finset I) :
    cross (paint E F) (pureWord E false) = E ∧
    cross (pureWord E false) (paint E F) = ∅ := by
  constructor <;> ext j <;> by_cases he : j ∈ E <;> simp [mem_cross,paint,pureWord,he]

theorem neg_cross (hd : Disjoint E F) :
    cross (pureWord F true) (paint E F) = F ∧
    cross (paint E F) (pureWord F true) = ∅ := by
  constructor <;> ext j <;> by_cases hf : j ∈ F
  · have he : j ∉ E := fun h => disjoint_left.mp hd h hf
    simp [mem_cross,paint,pureWord,he,hf]
  all_goals simp [mem_cross,pureWord,hf]

theorem mixed (hi : i ∉ S) (hx : Sharp (insert i S) Γ X)
    (hu : Formed S Γ (cut S X i true)) (hd : Disjoint E F)
    (he : E ⊆ S) (hf : F ⊆ S) (ha : Ban Γ E) (hb : Ban Γ F)
    (he' : Γ (insert i E)) (hf' : Γ (insert i F))
    (hE : pureWord E false ∈ both S X i)
    (hF : pureWord F true ∈ both S X i) : False := by
  have hz : passive (paint E F) = F := passive_paint fun j hj =>
    mem_compl.mpr fun h => disjoint_left.mp hd h hj
  have h₀ := paint_in he hf
  have hw := hu.admits h₀ (by rwa [painted]) (by rwa [hz])
  have hn := mem_cube.mp h₀ _ hi
  obtain ⟨h₁,_,hD⟩ := mem_both.mp hE
  obtain ⟨h₂,hA,_⟩ := mem_both.mp hF
  have hm := mem_cube.mp h₁ _ hi
  have hk := mem_cube.mp h₂ _ hi
  rcases (hx.sections hi).nonzero hw with h|h
  · exact hx.safe _ h _ hD (by simp [cross_put hm,(pos_cross E F).2])
      (by simpa [cross_put hn,(pos_cross E F).1])
  exact hx.safe _ hA _ h (by simp [cross_put hn,(neg_cross hd).2])
    (by simpa [cross_put hk,(neg_cross hd).1])

omit [Fintype I] in
theorem part_forbidden (ht : Edge Γ T) (he : E ⊆ T) (hf : F ⊆ T)
    (hd : Disjoint E F) (hne : F.Nonempty) (hg : contract Γ i E) :
    Ban Γ E ∧ Γ (insert i E) := by
  obtain ⟨j,hj⟩ := hne
  have ha : Ban Γ E := by
    intro U hu
    exact ht.2 U ⟨hu.trans he,fun hh => disjoint_left.mp hd (hu (hh (hf hj))) hj⟩
  exact ⟨ha,hg.resolve_left (ha _ (Subset.refl _))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
