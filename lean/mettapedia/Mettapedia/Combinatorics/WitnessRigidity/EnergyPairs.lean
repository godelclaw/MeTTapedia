import Mettapedia.Combinatorics.WitnessRigidity.EnergyTransport

/-!
# Sharp common-zero theorem and a separating-image bound
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I Y : Type*} [Fintype I] [AddCommGroup Y] [Module F Y] [Fintype Y]

theorem zeros (Q : (I → Site) → Y) (A : Finset (I → Site))
    (q : ∀ f g u v, Q f - Q (f+u) - (Q (f+v) - Q (f+v+u)) =
      Q g - Q (g+u) - (Q (g+v) - Q (g+v+u)))
    (fiber : ∀ f, f ∈ A ↔ Q f = 0)
    (legal : ∀ f ∈ A, ∀ i, f i ≠ (1,2) ∧ f i ≠ (2,1)) :
    A.card ≤ 6^Fintype.card I ∧
      (A.card = 6^Fintype.card I → ∀ f, f ∈ A ↔ ∀ i, (f i).1 + (f i).2 ≠ 0) := by
  classical
  let e := back I
  let U := A.map e.symm.toEquiv.toEmbedding
  have g (a) : a ∈ U ↔ e a ∈ A := by
    simp [U]
  have z (a) : a ∈ U ↔ (Q ∘ e) a = 0 := (g a).trans (fiber _)
  have s (a) (ha : a ∈ U) : allowed a := (back_ok a).mpr (legal _ ((g a).mp ha))
  have b := change_inputs (second q) e
  have n : U.card = A.card := card_map _
  refine ⟨n ▸ six b z s,fun eq f => ?_⟩
  have u := extreme b z s (n.trans eq)
  have v := g (e.symm f)
  rw [LinearEquiv.apply_symm_apply,u] at v
  rw [← v]
  simp only [thick,mem_filter,mem_univ,true_and]
  rfl

theorem image_floor (b : Y) (L : (I → Site) →ₗ[F] Y)
    (B : (I → Site) →ₗ[F] (I → Site) →ₗ[F] Y) :
    let G : Set (I → Site) := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    let P := fun x => b + L x + B x x
    (∀ x ∈ G, ∀ y, y ∉ G → P x ≠ P y) →
      49^Fintype.card I ≤ (P '' G).ncard * 36^Fintype.card I := by
  classical
  intro G P s
  let A := (P '' G).toFinset
  have good (p) : (P ∘ back I) p ∈ A ↔ allowed p := by
    rw [back_ok]
    change (P ∘ back I) p ∈ A ↔ back I p ∈ G
    rw [Function.comp_apply,Set.mem_toFinset]
    constructor
    · rintro ⟨x,hx,t⟩
      by_contra n
      exact s x hx _ n t
    intro g
    exact ⟨_,g,rfl⟩
  rw [Set.ncard_eq_toFinset_card']
  exact
    colors (change_inputs (affine_bilinear b L B) (back I)) A good

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
