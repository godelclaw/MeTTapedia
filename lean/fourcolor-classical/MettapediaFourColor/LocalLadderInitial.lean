import MettapediaFourColor.LocalLadderCharge
import MettapediaFourColor.LocalLadderSingle
import MettapediaFourColor.LocalLadderTariffCap

/-! Initialize the row bound at either end of the actual graph. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

variable {S : Finset (V k)} {C : Edges k}

def Budget (S : Finset (V k)) (C : Edges k) (b : Bool) (i : ℕ) : Prop :=
  ∃ c, c ≤ (interior C b i).card ∧
    Bound i (c + (incoming S b i).card) (below S b i).card (incoming S b i)

theorem Border.begin_budget (p : Border S C) (b : Bool) : Budget S C b 0 := by
  let A := posts S b false
  let B := posts S b true
  let U := ties S b false
  let W := ties S b true
  let r := (xorSet U W).card
  let c := (invoice S b).card
  let w := incoming S b 0
  have x : c = railCost A U + railCost B W + r := amount S b
  have a : (below S b 0).card ≤ A.card + U.card + B.card + W.card := bank_all S b
  have y : w.card = A.card + B.card + tips A + tips B := count_sockets S b
  by_cases e : A.card + U.card + B.card + W.card = 0
  · have u : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have v : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have z : w.card = 0 := by rw [y,u,v]; simp [tips,tipCount]
    refine ⟨0,Nat.zero_le _,.inl ⟨?_,?_,z⟩⟩
    · exact zero_add _ |>.trans z
    omega
  refine ⟨c,p.charge b,?_⟩
  change Bound 0 (c+w.card) (below S b 0).card w
  by_cases d : c + w.card ≤ 5
  · have m := xor_lower U W
    obtain ⟨s,t,u⟩ := cap_bound (r := r) (rail_bound A U) (rail_bound B W)
      m.1 m.2 (by omega)
    have f : c + w.card ≤ 4 → (pairs 0 w).card = 0 := by
      intro g
      apply single
      change A.card + B.card ≤ 1
      exact t (by omega)
    have v := Ladder.rung_count 0 w
    unfold Bound
    omega
  exact .inr (.inr (.inr (.inr (.inr (by omega)))))

end
end FourColor.Augment.Local.Ladder
