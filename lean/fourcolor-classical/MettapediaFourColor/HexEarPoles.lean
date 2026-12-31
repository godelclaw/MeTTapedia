import MettapediaFourColor.HexEarLayout

/-!
# Two connected branches on opposite arcs of the hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W}

def Touch (H : SimpleGraph W) (x : W) (L : Set W) := ∃ y ∈ L, H.Adj x y

/-- An interior can be reduced to the indicated two poles. Surplus
edges and interior vertices are allowed. -/
structure Poles (H : SimpleGraph W) (B : Set W) (z : Fin 6 → W) (L R : Set W) : Prop where
  left : L ⊆ B
  right : R ⊆ B
  apart : Disjoint L R
  solidL : Solid H L
  solidR : Solid H R
  link : Meets H L R
  arc : ∀ i : Fin 6, i.val ≤ 3 → Touch H (z i) L
  way : ∀ i : Fin 6, i = 0 ∨ 3 ≤ i.val → Touch H (z i) R

/-- The extra required vertex may be in either pole or neither. -/
structure Deep (H : SimpleGraph W) (B : Set W) (z : Fin 6 → W) : Prop where
  connected : Solid H B
  size : 3 ≤ B.ncard
  model : ∃ L R, Poles H B z L R

theorem Poles.tip (p : Poles H B z L R) : Touch H (z 0) B := by
  obtain ⟨x,l,e⟩ := p.arc 0 (by decide)
  exact ⟨x,p.left l,e⟩

theorem Deep.tip (p : Deep H B z) : Touch H (z 0) B := by
  obtain ⟨L,R,e⟩ := p.model
  exact e.tip

theorem Deep.solid (p : Deep H B z) : Solid H (insert (z 0) B) := by
  obtain ⟨y,h,e⟩ := p.tip
  rw [← Set.singleton_union]
  exact (singleton_solid H (z 0)).union p.connected rfl h e

theorem Seam.site (e : Seam H A B z z') (a : Deep H A z) :
    RingCut.Site H (insert (z' 0) B) A (z 0) := ⟨⟨z' 0,.inl rfl,e.join⟩,a.tip⟩

theorem Poles.spare [Finite W] (p : Poles H B z L R) (n : 3 ≤ B.ncard) :
    ∃ b ∈ B, L ≠ {b} ∧ R ≠ {b} := by
  obtain ⟨x,u,y,v,_⟩ := p.link
  have b : ¬ B ⊆ {x,y} := by
    intro k
    have le := n.trans (Set.ncard_le_ncard k)
    have ne : x ≠ y := fun e => Set.disjoint_left.mp p.apart (e ▸ u) v
    simp [ne] at le
  obtain ⟨w,m,h⟩ := Set.not_subset.mp b
  refine ⟨w,m,fun l => h (.inl (Eq.symm ?_)),fun r => h (.inr (Eq.symm ?_))⟩
  · exact (show x ∈ ({w} : Set W) from l ▸ u)
  · exact (show y ∈ ({w} : Set W) from r ▸ v)

/-- Sites zero through five are the retained cycle, six is the tip
from the opposite cycle and seven and eight are the two poles. -/
def branches (z z' : Fin 6 → W) (L R : Set W) (i : N) : Set W :=
  if h : i.val < 6 then {z ⟨i.val,h⟩}
  else if i = 6 then {z' 0} else if i = 7 then L else R

theorem roles (i : N) :
    (∃ j, i = rim j) ∨ i = 6 ∨ i = 7 ∨ i = 8 :=
  (show ∀ i : N, (∃ j, i = rim j) ∨ i = 6 ∨ i = 7 ∨ i = 8 by decide +kernel) i

theorem at_rim (i) : branches z z' L R (rim i) = {z i} :=
  dite_eq_left i.isLt

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
