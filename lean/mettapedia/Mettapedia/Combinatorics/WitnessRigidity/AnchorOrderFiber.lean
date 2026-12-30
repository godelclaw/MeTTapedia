import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPalette

/-!
# One common matching and a sequence of bins suffice on a fiber
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable [Fintype I] [Fintype H] [Fintype P] [Fintype K] [Fintype Y]
  {c : H × P → H × P → ℝ} {bin : H → H → P → K} {R : H × P → H × P → Prop}
  {a d : ℝ}

omit [Fintype H] in
theorem Safe.fiber (h : Safe c bin) (hc : Normal c)
    {r : I → Option Bool} {f : P → H}
    (z : Y → I → H × P) (hz : Function.Injective z) (ht : ∀ y, Tagged r f (z y))
    (hb : Fintype.card Y < 2 ^ b)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hk : (Fintype.card P : ℝ) * Fintype.card K ≤ a*d) :
    (number (fun y y' => Dangerous R c I (z y) (z y')) : ℝ) ≤
      b * ∏ i, weights (Fintype.card P) a d (r i) := by
  rcases isEmpty_or_nonempty Y with hy|hy
  · have hh (s) : 0 ≤ weights (Fintype.card P) a d s := by
      cases s with
      | none => exact Nat.cast_nonneg _
      | some t => cases t <;> assumption
    apply le_trans (b := 0)
    · exact_mod_cast (below _).trans (Fintype.card_eq_zero_iff.mpr hy).le
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => hh _)
  obtain ⟨g,w,he⟩ := together z ht hb
  let paint (y : Y) := (w y, report bin (g (w y)) (z y))
  have hp : Proper (fun y y' => Dangerous R c I (z y) (z y')) paint := by
    intro x y hr hu
    obtain ⟨hh,hg⟩ := Prod.mk.inj hu
    have hx := he x
    rw [hh] at hx hg
    exact hz (h.same hc _ (ht x) (ht y) hx (he y) hg hr.2)
  have hl := upper hp
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin] at hl
  have hh := factors (g (w (Classical.arbitrary Y))) (Fintype.card P) a d
  rw [hh]
  refine (Nat.cast_le.mpr hl).trans ?_
  push_cast
  let m := (Fintype.card P : ℝ)
  let k := (Fintype.card K : ℝ)
  let t := Fintype.card (Left r)
  let l := Fintype.card (Rest r)
  calc
    _ = b * (m^l * (m*k)^t) := by simp only [m,k,t,l,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hk _) (by positivity)) (by positivity)

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
