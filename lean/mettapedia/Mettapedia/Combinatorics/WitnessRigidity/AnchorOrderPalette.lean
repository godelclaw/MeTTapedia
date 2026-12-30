import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTogether

/-!
# Counting the palette over roles with two arbitrary endpoint weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

theorem partition [Fintype X] [Fintype Y] (z : X → Y) (R : X → X → Prop) :
    number R ≤ ∑ y, number (fun x x' : {x // z x = y} => R x.val x'.val) := by
  let T (y : Y) (x x' : {x // z x = y}) := R x.val x'.val
  choose s hs using fun y => realize (T y)
  let paint (x : X) : Σ y, Fin (number (T y)) := ⟨z x,s (z x) ⟨x,rfl⟩⟩
  have hh (y : Y) (x : {x // z x = y}) : paint x.val = ⟨y,s y x⟩ := by
    obtain ⟨x,rfl⟩ := x
    rfl
  have safe : Proper R paint := by
    intro x x' h he
    have hu : z x = z x' := congrArg Sigma.fst he
    let a : {t // z t = z x'} := ⟨x,hu⟩
    let b : {t // z t = z x'} := ⟨x',rfl⟩
    have hs' : s _ a = s _ b := by
      change paint a.val = paint b.val at he
      rw [hh _ a, hh _ b] at he
      simpa using he
    exact congrArg Subtype.val (hs _ a b h hs')
  simpa only [Fintype.card_sigma,Fintype.card_fin,T] using upper safe

def weights (m a d : ℝ) : Option Bool → ℝ
  | none => m
  | some false => a
  | some true => d

variable [Fintype I]

theorem factors {r : I → Option Bool} (e : Left r ≃ Right r) (m a d : ℝ) :
    (∏ i, weights m a d (r i)) = m ^ Fintype.card (Rest r) *
      (a*d) ^ Fintype.card (Left r) := by
  rw [← Fintype.prod_fiberwise r (fun i => weights m a d (r i))]
  have hh (v : Option Bool) : (∏ i : Slot r v, weights m a d (r i)) =
      weights m a d v ^ Fintype.card (Slot r v) := by
    calc
      _ = ∏ _i : Slot r v, weights m a d v := prod_congr rfl fun i _ =>
        congrArg _ i.property
      _ = _ := by simp
  rw [Fintype.prod_option,Fintype.prod_bool,hh,hh,hh,mul_pow]
  change m ^ _ * (d ^ Fintype.card (Right r) * a ^ Fintype.card (Left r)) = _
  rw [← Fintype.card_congr e,mul_comm (d ^ _)]

theorem weight_sum (I : Type*) [Fintype I] [DecidableEq I] (m a d : ℝ) :
    (∑ r : I → Option Bool, ∏ i, weights m a d (r i)) = (m+a+d)^Fintype.card I := by
  rw [← Fintype.prod_sum (fun _i : I => weights m a d)]
  simp [Fintype.sum_option,weights,add_comm,add_left_comm]

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
