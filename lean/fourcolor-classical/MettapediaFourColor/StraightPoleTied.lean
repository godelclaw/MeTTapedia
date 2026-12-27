import MettapediaFourColor.StraightPoleDebtGain

/-!
# A second loss next to the first one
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


omit [Fintype W] in
theorem tied (free : NoTriangle G) (ha : 7 ≤ G.degree a) (hb : 7 ≤ G.degree b)
    (hc : 7 ≤ G.degree c) (ai : G.Adj a i) (ib : G.Adj i b) (ne : b ≠ a)
    (ac : a ≠ c) (aj : G.Adj a j) (jc : G.Adj j c) (near : j = i ∨ G.Adj i j) :
    c = b := by
  refine free a ha c b ⟨ac,hc,.cons aj (.cons jc .nil),by simp⟩
    ⟨ne.symm,hb,.cons ai (.cons ib .nil),by simp⟩ ?_
  rcases near with rfl | ij
  · exact ⟨.cons jc.symm (.cons ib .nil),by simp⟩
  exact ⟨.cons jc.symm (.cons ij.symm (.cons ib .nil)),by simp⟩

theorem pin_high (hard : Stalled G ∅ U)
    (p : Pin (watch G ∅ (bank G U)) (bank G U) b) : 7 ≤ G.degree b := by
  have t : Block G ∅ (bank G U) b := p.2.resolve_left (fun k => k)
  exact (t.bank_large hard).1

/-- On the link of i skip b. A first surviving vertex after a loss
is blocked. It can only be a, so a itself borders a second loss. -/
theorem linked_losses (row : Around G) (free : NoTriangle G)
    (hard : Stalled G ∅ U) (t : Block G ∅ (bank G U) a)
    (ai : G.Adj a i) (ni : i ∉ bank G U) (ib : G.Adj i b) (ne : b ≠ a)
    (pin : Pin (watch G ∅ (bank G U)) (bank G U) b) :
    ∃ d, G.Adj a d ∧ G.Adj i d ∧ d ∉ bank G U := by
  have ha := (t.bank_large hard).1
  have hb := pin_high hard pin
  obtain ⟨_,w,nw,iw⟩ := broad_bank.next ni
  by_contra no
  apply show a ∉ bank G U → False from fun h => h t.1
  refine row i b (fun x => x ∉ bank G U) ?_ w a iw ai.symm
    (fun eq => nw (eq.symm ▸ pin.1)) ne.symm nw
  intro x y ix iy _ yb xy nx my
  by_cases ya : y = a
  · exact no ⟨x,ya ▸ xy.symm,ix,nx⟩
  have block : Block G ∅ (bank G U) y :=
    ⟨my,fun h => h,i,x,ix.ne,iy.symm,xy.symm,ni,nx⟩
  exact yb (tied free ha hb (block.bank_large hard).1 ai ib ne (Ne.symm ya) ai iy (.inl rfl))

end
end FourColor.Augment.Local.Straight.Surround
