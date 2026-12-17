import Mettapedia.Combinatorics.WitnessRigidity.ClashBetween

/-!
# Strict half-rate exclusion from a single regular center
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

variable [Fintype I]

theorem row_cap (x : Vec I) [Fintype {v : Vec I // Valid x v}] :
    Fintype.card {v : Vec I // Valid x v} ≤ 3^supportSize x := by
  classical
  let read (v : {v : Vec I // Valid x v}) : Vec (active x) := fun i => v.val i.val
  have inj : Function.Injective read := by
    intro v w h
    apply Subtype.ext
    funext i
    by_cases g : x i = 0
    · exact (v.property i g).trans (w.property i g).symm
    exact congrFun h ⟨i,g⟩
  apply (Fintype.card_le_of_injective read inj).trans_eq
  rw [Fintype.card_fun,show Fintype.card F = 3 from ZMod.card _]
  unfold supportSize
  congr 1


theorem regular_bound [Fintype Z] (p : Quadratic P)
    (s : ∀ x y, (∃ z, P (x,y) = T (x,z)) ↔ Valid x y)
    (x b u : Vec I) (t : Midpoint T x u) (a : Signs (x+u)) (d : Signs (x-u))
    (inj : Regular P x b) (k : ℕ) (g : Fintype.card Z = 3^k)
    (n : 2*k ≤ Fintype.card I) : k ≤ supportSize x := by
  classical
  have z : Fintype.card Z * Fintype.card Z ≤ Fintype.card (Vec I) := by
    rw [g,← pow_add]
    simpa only [Vec,Fintype.card_fun,F,ZMod.card,two_mul] using
      Nat.pow_le_pow_right (by decide : 0 < 3) n
  let := Fintype.ofFinite {v : Vec I // Valid x v}
  have v := (between p s x b u t a d inj z).trans (row_cap x)
  rw [g] at v
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_right (by decide : 1 < 3) h).not_ge v

theorem strict [Fintype Z] [AddCommGroup Z] [Module F Z] (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x y, (∃ z, P (x,y) = T (x,z)) ↔ Valid x y)
    {x b : Vec I} (inj : Regular P x b) (small : supportSize x < finrank F Z) :
    Fintype.card I < 2 * finrank F Z := by
  obtain ⟨u,a,d⟩ := endpoints x
  exact lt_of_not_ge fun n => small.not_ge (regular_bound p s x b u (midpoint t _ _) a d inj _
    (Energy.pow_card Z) n)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
