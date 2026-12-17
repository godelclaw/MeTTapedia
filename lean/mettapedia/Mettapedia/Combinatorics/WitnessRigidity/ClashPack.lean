import Mettapedia.Combinatorics.WitnessRigidity.ClashStrict

/-!
# An injective ternary derivative packs a full space of differences
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

theorem Regular.pack {x b : Vec I} (r : Regular P x b) (p : Quadratic P)
    (u : Vec I) : Function.Injective
      (fun y => P (x+u,b+y) - P (x-u,b-y)) := by
  intro a c h
  have g (y : Vec I) :
      relative P x b y - relative P x b (-y) =
      relative P (x+u) b y - relative P (x-u) b (-y) := by
    rw [← relative_add p,← relative_sub p,map_neg]
    abel
  apply r.injective
  dsimp only
  rw [g,g]
  simp only [relative,← sub_eq_add_neg] at h ⊢
  linear_combination (norm := abel) h

theorem Regular.volume [Fintype I] [Fintype Z] {x b : Vec I}
    (r : Regular P x b) (p : Quadratic P)
    (s : ∀ a, Signs a → ∀ y, ∃ z, P (a,y) = T (a,z)) :
    3^Fintype.card I ≤ Fintype.card Z * Fintype.card Z := by
  classical
  obtain ⟨u,i,j⟩ := endpoints x
  choose v e using s (x+u) i
  choose w g using s (x-u) j
  let code (y : Vec I) := (v (b+y),w (b-y))
  have inj : Function.Injective code := by
    intro a c h
    obtain ⟨k,l⟩ := Prod.mk.inj h
    apply r.pack p u
    dsimp
    rw [e,e,g,g,k,l]
  simpa only [Vec,Fintype.card_fun,F,ZMod.card,Fintype.card_prod] using Fintype.card_le_of_injective code inj

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
