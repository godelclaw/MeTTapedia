import MettapediaFourColor.StraightPoleQuarterGain

/-!
# Two nonadjacent large vertices with a common neighbour have no large neighbours
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

def AcrossSite (G : SimpleGraph W) [G.LocallyFinite] (a z : W) :=
  ∃ b, 7 ≤ G.degree b ∧ G.Adj z b ∧ b ≠ a ∧ ¬G.Adj a b

def SharedSite (G : SimpleGraph W) [G.LocallyFinite] (a z : W) :=
  AcrossSite G a z ∧ ∃ p, BareFive G p ∧ G.Adj z p

attribute [local instance] Classical.propDecidable

/-- Count a single position twice, or a shared position once on each rim. -/
def tokenAt (G : SimpleGraph W) [G.LocallyFinite] (a z : W) : ℕ :=
  if Touch G a then 0 else
    if SingleSite G a z then 2 else if SharedSite G a z then 1 else 0

variable {a b z t : W}

theorem AcrossSite.lone (free : NoTriangle G) (high : 7 ≤ G.degree a)
    (az : G.Adj a z) (site : AcrossSite G a z) : ¬Touch G a := by
  obtain ⟨b,hb,zb,ne,ab⟩ := site
  rintro ⟨u,au,d⟩
  have eq := free a high b u
    ⟨ne.symm,hb,.cons az (.cons zb .nil),by simp⟩
    ⟨au.ne,d,.cons au .nil,by simp⟩
    ⟨.cons zb.symm (.cons az.symm (.cons au .nil)),by simp⟩
  exact ab (eq.symm ▸ au)

theorem token_two (lone : ¬Touch G a) (single : SingleSite G a z) :
    tokenAt G a z = 2 := by simp [tokenAt,lone,single]

theorem token_one (lone : ¬Touch G a) (both : SharedSite G a z) :
    1 ≤ tokenAt G a z := by
  simp only [tokenAt,lone,both,↓reduceIte]
  split <;> decide

theorem token_pos (h : 0 < tokenAt G a z) :
    SingleSite G a z ∨ SharedSite G a z := by
  by_contra! no
  simp [tokenAt,no.1,no.2] at h

theorem token_le : tokenAt G a z ≤ 2 := by
  unfold tokenAt
  split_ifs <;> decide

end
end FourColor.Augment.Local.Straight.Surround
