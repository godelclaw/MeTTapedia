import MettapediaFourColor.LocalLadderMetric

/-! # Two protected routes between the halves of the far cap

With meridians numbered from either end, the cuts between halves
of the other end are at 5/6 and m+5/m+6. Their folded coordinates
are separated by more than twice the move radius. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def Break (b : Bool) (j : I k) := splitAt (localAt (!b) j)
def strand (b q : Bool) (x : X k) := col b q (mid x)
def Crossing (b q : Bool) (y : Y k) : Prop :=
  Break b (strand b q (lo y)) ≠ Break b (strand b q (hi y))

theorem opp (b q : Bool) (i : J k) :
    localAt (!b) (col b q i) = swap (ray q i) := by
  cases b <;> simp [col,localAt]

def lead (k : ℕ) : Y k := ⟨4,by have := wide k; omega⟩
def trail (k : ℕ) : Y k := ⟨m k-8,by have := wide k; omega⟩

theorem upper (k : ℕ) (b : Bool) : Crossing b false (lead k) := by
  have := wide k
  simp only [Crossing,Break,strand,opp,lo,hi,lead,mid,splitAt,swap,ray]
  simp
  omega

theorem lower (k : ℕ) (b : Bool) : Crossing b true (trail k) := by
  have := wide k
  simp only [Crossing,Break,strand,opp,lo,hi,trail,mid,splitAt,swap,ray]
  simp
  split_ifs <;> omega

def Safe (w : ℕ) (i : ℕ) := w + k < i ∨ i + k < w

theorem safe (b : Bool) (w : ℕ) :
    ∃ q, ∃ y : Y k, Crossing b q y ∧ Safe (k := k) w (y.val+1) ∧ Safe (k := k) w (y.val+2) := by
  by_cases a : k + 6 < w
  · exact ⟨false,lead k,upper k b, .inr (by simp only [lead]; omega),
      .inr (by simp only [lead]; omega)⟩
  refine ⟨true,trail k,lower k b,.inl ?_,.inl ?_⟩ <;> simp only [trail,m] <;> omega

theorem on_strand (b q : Bool) (x : X k) (t : Row k) :
    pos b (line b t (strand b q x)) = x.val+1 := by
  simp [line,bar,strand,pos,mid]

end
end FourColor.Augment.Local.Ladder
