import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceComparison
import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceSharp

/-!
# An unbounded gap with exactly the same histogram of mask counts
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
namespace Twist
variable {W : Type*} [AddCommGroup W]
variable [Fintype W] {p : Word (Mix W) → Bool}

theorem compare (h : Binary W) (hp : Alternates p) :
    Comparison p (twist W) (axis W) ((Fintype.card W)^2) (4 * volume (Mix W)) :=
  comparison (binary h) hp _ _ (Nat.mul_pos (by decide) positive)
    ⟨fixed_bound h hp,fixed_exact h hp⟩ (optimum h _ _)

abbrev V (r : ℕ) := Fin r → ZMod 2

theorem size (r : ℕ) : Fintype.card (V r) = 2^r := by simp [V,ZMod.card]

theorem group_size (r : ℕ) : Fintype.card (Mix (V r)) = 2 * 4^r := by
  rw [show Fintype.card (Mix (V r)) = 2 * (Fintype.card (V r) * Fintype.card (V r))
    by simp [Mix,ZMod.card],size,← mul_pow]
  rfl

theorem positions (r : ℕ) : Fintype.card (Site (Mix (V r))) = 2 * (2 * 4^r - 1) := by
  have he : Fintype.card (NZ (Mix (V r))) = Fintype.card (Mix (V r)) - 1 := by
    simp [NZ,Ne,Fintype.card_subtype_compl]
  rw [show Fintype.card (Site (Mix (V r))) =
      Fintype.card (NZ (Mix (V r))) + Fintype.card (NZ (Mix (V r))) from Fintype.card_sum,
    he,group_size,← two_mul]

theorem gap (r : ℕ) :
    ∃ (p : Word (Mix (V r)) → Bool) (b : ℕ), Alternates p ∧
      Comparison p (twist (V r)) (axis (V r)) (4^r) b := by
  have h : Binary (V r) := by
    intro x
    funext j
    exact (by decide : ∀ a : ZMod 2, a+a = 0) (x j)
  have he : Fintype.card (V r) ^ 2 = 4^r := by rw [size,pow_two,← mul_pow]; rfl
  have hh (G : Type) [Fintype G] [AddCommGroup G] :
      ∃ p : Word G → Bool, Alternates p := ⟨even,alternates⟩
  obtain ⟨p,hp⟩ := hh (Mix (V r))
  exact ⟨p,_,hp,he ▸ compare h hp⟩

end Twist
end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
