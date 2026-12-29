import MettapediaFourColor.LocalPortPackHeptagonRead

/-!
# An integral pentagon law for 7 sites
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Heptagon

/-- A and D may be reduced by the same amount, putting it in B
and C instead. Similarly E and F may be transferred to B and K.
After these two choices the remaining split is the one at a hexagon. -/
theorem distribute {v : Fin 55 → ℤ} (pos : ∀ i, 0 ≤ v i) (h : ∀ i, rows v i = 0) :
    ∃ a : Fin 11 → ℤ, (∀ i, 0 ≤ a i) ∧ v = draw a := by
  have eq := recover v h
  let a := max (v 13 - v 28) 0
  let d := max (v 28 - v 13) 0
  let e := max (v 13 - v 3) 0
  let f := max (v 3 - v 13) 0
  let b := v 13 - a - e
  have A : 0 ≤ a := le_max_right _ _
  have D : 0 ≤ d := le_max_right _ _
  have E : 0 ≤ e := le_max_right _ _
  have F : 0 ≤ f := le_max_right _ _
  have B : 0 ≤ b := by
    have q : v 22 = v 3 + v 28 - v 13 := congrFun eq 22
    have := pos 13
    have := pos 28
    have := pos 3
    have := pos 22
    unfold b a e
    omega
  have da : d - a = v 28 - v 13 := by unfold d a; omega
  have fe : f - e = v 3 - v 13 := by unfold f e; omega
  have b0 : b = v 13 - a - e := rfl
  have V : 0 ≤ v 0 - a := by
    have q : v 32 = v 0 + v 28 - v 13 := congrFun eq 32
    have := pos 32
    have := pos 0
    unfold a
    omega
  have W : 0 ≤ v 30 - e := by
    have q : v 19 = v 3 + v 30 - v 13 := congrFun eq 19
    have := pos 19
    have := pos 30
    unfold e
    omega
  have P : 0 ≤ v 1 - a := by
    have q : v 20 = v 1 + v 28 - v 13 := congrFun eq 20
    have := pos 20
    have := pos 1
    unfold a
    omega
  have Q : 0 ≤ v 15 - e := by
    have q : v 8 = v 0 + v 3 + v 6 + v 30 - v 1 - v 13 := congrFun eq 8
    have t : v 15 = v 0 + v 6 + v 30 - v 1 := congrFun eq 15
    have := pos 8
    have := pos 15
    unfold e
    omega
  have sum : (v 1 - a) + (v 15 - e) = v 6 + (v 0 - a) + (v 30 - e) := by
    have t : v 15 = v 0 + v 6 + v 30 - v 1 := congrFun eq 15
    omega
  obtain ⟨g,c,i,j,l,k,G,C,I,J,L,K,u,s,t,p,q⟩ := split_three (pos 6) V W P Q sum
  refine ⟨![a,b,c,d,e,f,g,l,i,j,k],?_,eq.trans ?_⟩
  · intro x
    fin_cases x
    exacts [A,B,C,D,E,F,G,L,I,J,K]
  clear pos h eq A B C D E F G I J L K V W P Q sum
  funext x
  fin_cases x <;> dsimp [read,draw] <;> grind only

theorem packs {W : Type} {H : SimpleGraph W} {S : Finset (W → Ink)} {z : Fin 7 → W}
    (disk : Divides H z) (cl : Closed H S) (ok : ∀ p ∈ S, Admissible (p ∘ z)) :
    ∃ a : Fin 11 → ℤ, Describes pieces S z Admissible a := by
  obtain ⟨a,nonneg,eq⟩ := distribute (positive tag) (relation disk cl ok)
  refine ⟨a,nonneg,fun w hw => ?_⟩
  rw [of_tag tag faithful ok hw,eq,count_rule]
  exact Finset.sum_congr rfl fun i _ => by rw [permits hw]


end Heptagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
