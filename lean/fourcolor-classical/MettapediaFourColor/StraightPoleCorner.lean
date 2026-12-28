import MettapediaFourColor.StraightPoleThreeRich

/-!
# Every lost vertex on the frontier sees two degree-seven corners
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


def Fringe (G : SimpleGraph W) (U : Finset W) (i : W) :=
  i ∉ bank G U ∧ ∃ a ∈ bank G U, G.Adj i a

def CornerAt (G : SimpleGraph W) (U : Finset W) (i a : W) :=
  a ∈ bank G U ∧ G.Adj i a ∧ ∃ j ∉ bank G U, G.Adj i j ∧ G.Adj a j

omit [G.LocallyFinite] in
theorem CornerAt.block (p : CornerAt G U i a) (ni : i ∉ bank G U) :
    Block G ∅ (bank G U) a := by
  obtain ⟨m,e,j,n,h,f⟩ := p
  exact ⟨m,fun t => t,i,j,h.ne,e.symm,f,ni,n⟩

theorem CornerAt.only (p : CornerAt G U i a) (ni : i ∉ bank G U)
    (hard : Stalled G ∅ U) (low : G.degree a ≤ 7)
    (e : G.Adj a d) (nd : d ∉ bank G U) : i = d ∨ G.Adj i d := by
  obtain ⟨m,ia,j,nj,ij,aj⟩ := p
  have loss : PairLoss G U a i j := ⟨ij.ne,ia.symm,aj,(off_bank.mp ni).1,(off_bank.mp nj).1⟩
  rcases loss.fixed hard (under_bank ia.symm m ni) (fun k => k) low e (off_bank.mp nd).1
      with rfl|rfl
  · exact .inl rfl
  exact .inr ij

theorem other_live (dual : Twice G) (hard : Stalled G ∅ U)
    (low : ∀ a, G.degree a ≤ 7) (h : Fringe G U i) (d : W) :
    ∃ a ∈ bank G U, G.Adj i a ∧ a ≠ d := by
  obtain ⟨ni,a,m,ia⟩ := h
  by_contra! no
  obtain ⟨x,y,n,ix,ax,iy,ay⟩ := dual ia
  have nx : x ∉ bank G U := fun t => ax.ne ((no a m ia).trans (no x t ix).symm)
  have ny : y ∉ bank G U := fun t => ay.ne ((no a m ia).trans (no y t iy).symm)
  have loss : PairLoss G U a i x :=
    ⟨ix.ne,ia.symm,ax,(off_bank.mp ni).1,(off_bank.mp nx).1⟩
  exact (loss.fixed hard (under_bank ia.symm m ni) (fun k => k) (low a)
    ay (off_bank.mp ny).1).elim iy.ne.symm n.symm

theorem other_corner (surf : Surface G) (hard : Stalled G ∅ U)
    (low : ∀ a, G.degree a ≤ 7) (h : Fringe G U i)
    (skip : d ∈ bank G U ∨ d = i) : ∃ a, CornerAt G U i a ∧ a ≠ d := by
  obtain ⟨a,ma,ia,ne⟩ := other_live surf.twice hard low h d
  obtain ⟨_,j,nj,ij⟩ := broad_bank.next h.1
  by_contra no
  have off : j ≠ d := fun k =>
    skip.elim (fun t => nj (k.symm ▸ t)) (fun e => ij.ne (e.symm.trans k.symm))
  apply show a ∉ bank G U → False from fun k => k ma
  refine surf.around i d (fun x => x ∉ bank G U) ?_ j a ij ia off ne nj
  intro x y ix iy _ yd xy nx my
  exact no ⟨y,⟨my,iy,x,nx,ix,xy.symm⟩,yd⟩

end
end FourColor.Augment.Local.Straight.Surround
