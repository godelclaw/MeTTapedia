import MettapediaFourColor.StraightPoleTied

/-!
# Two adjacent losses exhaust the allowance at seven
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood Port.Height Port.Wheel Port.Dual Port

variable [Fintype W] {U : Finset W} {a b c d i j : W}


/-- The extra endpoint forced by planar escape makes a third large
vertex within three steps of each of the first two. -/
theorem block_eight (row : Around G) (side : Flood.Sides G) (sq : Flood.Square G)
    (free : NoTriangle G) (hard : Stalled G ∅ U)
    (t : Block G ∅ (bank G U) a) : 8 ≤ G.degree a := by
  obtain ⟨ha,many⟩ := t.bank_large hard
  obtain ⟨v,m,e,_⟩ := many a
  obtain ⟨i,_,ai,ni,b,ib,ne,pin,_⟩ :=
    t.leads row (fun _ => broad_bank.next) ⟨v,e,m⟩ (d := a) (.inl rfl)
  have hb := pin_high hard pin
  obtain ⟨d,ad,id,nd⟩ := linked_losses row free hard t ai ni ib ne pin
  have loss : PairLoss G U a i d := ⟨id.ne,ai,ad,(off_bank.mp ni).1,(off_bank.mp nd).1⟩
  by_contra! low
  apply two_endpoints row side sq broad_bank t many pin.1
  constructor
  · intro j aj p
    exact free a ha j b ⟨aj.ne,pin_high hard p,.cons aj .nil,by simp⟩
      ⟨ne.symm,hb,.cons ai (.cons ib .nil),by simp⟩
      ⟨.cons aj.symm (.cons ai (.cons ib .nil)),by simp⟩
  intro k ak nk c kc risk
  by_cases eq : a = c
  · exact .inl eq.symm
  right
  apply tied free ha hb (pin_high hard risk.1) ai ib ne eq ak kc
  rcases loss.fixed hard (under_bank ai t.1 ni) t.2.1 (by omega) ak (off_bank.mp nk).1
    with h|h
  · exact .inl h
  exact .inr (h.symm ▸ id)

end
end FourColor.Augment.Local.Straight.Surround
