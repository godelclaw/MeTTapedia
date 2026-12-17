import Mettapedia.Combinatorics.WitnessRigidity.TwinExchange

/-!
# A complete count on the middle row
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

variable [Fintype X] [Fintype Z]

theorem exact_count (q : Quadratic Q)
    (inj : ∀ z, Function.Injective (fun y => Q (0,y,z)))
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (u : X) (p : ∀ t, ∃ z, Q (u,t,z) = 0) (m : ∀ t, ∃ z, Q (-u,t,z) = 0)
    (base : ∃ w, Q (0,0,w) = 0) :
    Fintype.card Z * Fintype.card Z = Fintype.card X ∧
      ∃ f : Z → X, Function.Injective f ∧ ∀ z, Q (0,f z,z) = 0 := by
  have r := make q u 0 (regular_all q inj 0) p m
  obtain ⟨g⟩ := r.fill n
  obtain ⟨w,e⟩ := base
  have ex (z : Z) : ∃ y, Q (0,y,z) = 0 := by
    obtain ⟨i,h⟩ := exchange q inj n u p m w
    obtain ⟨j,k⟩ := exchange q inj n u p m z
    exact ⟨j.symm (i 0),by rw [k,j.apply_symm_apply,← h,e]⟩
  choose f h using ex
  refine ⟨by rw [← Fintype.card_prod]; exact Fintype.card_congr g.cell,f,?_,h⟩
  intro b c v
  apply injective_at q inj n u p m (f b)
  dsimp
  rw [h b,v,h c]

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
