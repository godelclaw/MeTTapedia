import MettapediaFourColor.LocalPortPackHexagonRead

/-!
# An integral pentagon law for 6 sites
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

theorem distribute {v : Fin 20 → ℤ} (pos : ∀ i, 0 ≤ v i) (h : ∀ i, rows v i = 0) :
    ∃ a : Fin 6 → ℤ, (∀ i, 0 ≤ a i) ∧ v = draw a := by
  have eq := recover v h
  have sum : v 1 + v 7 = v 0 + v 10 + v 3 := by
    have e : v 7 = v 0 + v 3 + v 10 - v 1 := congrFun eq 7
    omega
  obtain ⟨a,b,d,c,e,f,ha,hb,hd,hc,he,hf,u,w,r,p,q⟩ :=
    split_three (pos 0) (pos 10) (pos 3) (pos 1) (pos 7) sum
  refine ⟨![a,b,c,d,e,f],?_,eq.trans ?_⟩
  · intro j
    fin_cases j
    exacts [ha,hb,hc,hd,he,hf]
  funext i
  fin_cases i <;> dsimp [read,draw] <;> omega

theorem packs {W : Type} {H : SimpleGraph W} {S : Finset (W → Ink)} {z : Fin 6 → W}
    (disk : Divides H z) (cl : Closed H S) (ok : ∀ p ∈ S, Admissible (p ∘ z)) :
    ∃ a : Fin 6 → ℤ, Describes pieces S z Admissible a := by
  obtain ⟨a,nonneg,eq⟩ := distribute (positive tag) (relation disk cl ok)
  refine ⟨a,nonneg,fun w hw => ?_⟩
  rw [of_tag tag faithful ok hw,eq,count_rule]
  exact Finset.sum_congr rfl fun i _ => by rw [permits hw]


end Hexagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
