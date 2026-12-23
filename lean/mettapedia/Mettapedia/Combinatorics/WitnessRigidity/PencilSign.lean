import Mettapedia.Combinatorics.WitnessRigidity.PencilField
import Mettapedia.Combinatorics.WitnessRigidity.CrossSharp

/-!
# Sign sampling on a ternary pencil
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

theorem sign_width : Width sign 1 := by
  intro c hc
  have t : ∀ c : F, c ≠ 0 → ∀ p q : Bool × Bool,
      sign p.1 + sign p.2 = c → sign q.1 + sign q.2 = c → p = q := by decide
  apply card_le_one.mpr
  intro p hp q hq
  simp only [mem_filter] at hp hq
  exact t c hc p q hp.2 hq.2

variable [Fintype I] [DecidableEq I]

theorem signs_bound (P : (I → F) → Y) {A : (I → F) → (I → F) →ₗ[F] Y}
    (g : Supported A) (h : Affine A) :
    2 ^ Fintype.card I ≤ #(univ.image (sample sign P A)) := by
  let _ : NeZero (2 : F) := ⟨by decide⟩
  have r := bound P g h sign_width
  rw [Fintype.card_bool,ZMod.card] at r
  change ((2*3) ^ Fintype.card I)^2 ≤
    #(univ.image (sample sign P A)) * 18 ^ Fintype.card I at r
  rw [← pow_mul,mul_comm (Fintype.card I),pow_mul,show (2*3)^2 = (2:ℕ)*18 by decide,mul_pow] at r
  exact Nat.le_of_mul_le_mul_right r (by positivity)

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
