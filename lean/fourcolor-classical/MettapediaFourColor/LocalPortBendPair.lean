import MettapediaFourColor.LocalPortBendWheel

/-!
# A heptagon and a pentagon on either end of the exchange edge

Start at the edge shared by x and k and walk around the two
faces in opposite senses. Reversing both walks covers the other
endpoint of that edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

variable {u m o l : W}

theorem Wheel.reverse {n : ℕ} [NeZero n] {v : Fin n → W} (a : Wheel H x v) :
    Wheel H x (fun i => v (-i)) := by
  refine ⟨a.inj.comp neg_injective,fun i => a.base _,fun i => ?_,fun j e => ?_⟩
  · have eq : -(i + 1) + 1 = -i := by abel
    have r := (a.next (-(i+1))).symm
    rw [eq] at r
    exact r
  obtain ⟨i,rfl⟩ := a.cover _ e
  exact ⟨-i,by rw [neg_neg]⟩

abbrev At (H : SimpleGraph W) (z : Fin 6 → W) (x y k : W) :=
  ∃ s u m o w t l, Corner H z x y k s u m o w t l

variable {v : Fin 7 → W} {p' : Fin 5 → W}

theorem pair (off : k ∉ Set.range z) (seven : Wheel H x v) (five : Wheel H k p')
    (first : v 0 = k) (start : p' 0 = x) (near : v 6 = p' 1) (far : v 1 = p' 4) :
    At H z x (v 6) k := by
  have xk : H.Adj x k := first ▸ seven.base 0
  have ky : H.Adj k (v 6) := near.symm ▸ five.base 1
  have ks : H.Adj k (v 1) := far.symm ▸ five.base 4
  have yt : H.Adj (v 6) (p' 2) := near.symm ▸ five.next 1
  have sl : H.Adj (v 1) (p' 3) := far.symm ▸ (five.next 3).symm
  refine ⟨v 1,v 2,v 3,v 4,v 5,p' 2,p' 3,⟨off,seven.base _,xk,
    seven.base _,seven.base _,seven.base _,seven.base _,seven.base _,ky,ks,
    seven.next 1,seven.next 2,seven.next 3,seven.next 4,seven.next 5,
    five.base _,yt,sl,(five.next 2).symm,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact seven.inj.ne (by decide)
  · exact seven.inj.ne (by decide)
  · exact seven.inj.ne (by decide)
  · exact seven.inj.ne (by decide)
  · rw [← start]; exact five.inj.ne (by decide)
  · intro j e
    obtain ⟨i,rfl⟩ := seven.cover _ e
    rw [← first]
    fin_cases i <;> simp
  intro j e
  obtain ⟨i,rfl⟩ := five.cover _ e
  rw [← start,near,far]
  fin_cases i <;> simp

theorem either (off : k ∉ Set.range z) (seven : Wheel H x v) (five : Wheel H k p')
    (first : v 0 = k) (start : p' 0 = x) (near : v 6 = p' 1) (far : v 1 = p' 4)
    (where' : y = v 1 ∨ y = p' 1) : At H z x y k := by
  rcases where' with rfl | rfl
  · exact pair off seven.reverse five.reverse first start far near
  rw [← near]
  exact pair off seven five first start near far


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
