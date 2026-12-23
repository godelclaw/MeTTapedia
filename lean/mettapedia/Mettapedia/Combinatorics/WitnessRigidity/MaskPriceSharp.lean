import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceTwist

/-!
# The best fixed pair earns exactly one share in the adaptive reward
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
namespace Twist
variable {W : Type*} [AddCommGroup W]
variable [Fintype W] {p : Word (Mix W) → Bool}

theorem price_count (h : Binary W) (s : Finset (Site (Mix W))) :
    (colors (twist W) (axis W) s).card ≤ 2 := by
  have he {g u : Mix W}
      (heq : pair (axis W) (mate (twist W) (axis W) g) =
        pair (axis W) (mate (twist W) (axis W) u)) : g.2 = u.2 := by
    apply determine h
    have hh : Sum.inr (mate (twist W) (axis W) g) ∈ pair (axis W) (mate (twist W) (axis W) u) :=
      by rw [← heq]; simp [pair]
    simpa [pair] using hh
  have hu : (univ : Finset (ZMod 2)).card = 2 := by simp [ZMod.card]
  apply le_trans _ hu.le
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  exact fun g hg u hu hgu => Prod.ext hgu (he
    (((mem_colors ..).mp hg).trans ((mem_colors ..).mp hu).symm))

theorem fixed_bound (h : Binary W) (hp : Alternates p) (s : Finset (Site (Mix W))) :
    paid (axis W) (leave (test (twist W) p) s) ≤ 4 * volume (Mix W) := by
  rw [fixed_pay (binary h) hp]
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (price_count h s))).trans_eq (by ring)

theorem fixed_exact (h : Binary W) (hp : Alternates p) :
    ∃ s, paid (axis W) (leave (test (twist W) p) s) = 4 * volume (Mix W) := by
  let s := pair (axis W) (mate (twist W) (axis W) 0)
  have he : (colors (twist W) (axis W) s).card = 2 :=
    le_antisymm (price_count h s) (two_colors (binary h) _ _)
  refine ⟨s,?_⟩
  rw [fixed_pay (binary h) hp,he]
  ring

theorem optimum (h : Binary W) (p : Word (Mix W) → Bool) (ψ : Equiv.Perm (Mix W)) :
    ceiling p ψ = (Fintype.card W)^2 * (4 * volume (Mix W)) := by
  rw [ceiling_eq (binary h)]
  have he : Fintype.card (Mix W) = 2 * (Fintype.card W * Fintype.card W) := by
    simp [Mix,ZMod.card]
  rw [he]
  ring

end Twist
end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
