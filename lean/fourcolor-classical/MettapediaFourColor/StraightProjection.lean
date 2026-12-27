import MettapediaFourColor.StraightRelease
import MettapediaFourColor.LocalVertexKempe

/-!
# Reading the quotient on the contracted vertices
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G n)

abbrev Label := Set.range (Region.group s.cell)
def label : V → s.Label := Set.rangeFactorization (Region.group s.cell)
abbrev quotient := G.map s.label

theorem grouped {i j : V} :
    s.label i = s.label j ↔ i = j ∨ ∃ k, i ∈ s.cell k ∧ j ∈ s.cell k := by
  constructor
  · intro eq
    have same : Region.group s.cell i = Region.group s.cell j := congrArg Subtype.val eq
    have : j ∈ Region.group s.cell i := same.symm ▸
      (show j ∈ Region.group s.cell j from .inl rfl)
    exact this.imp_left Eq.symm
  rintro (rfl|⟨k,u,v⟩)
  · rfl
  have whole {x} (m : x ∈ s.cell k) : Region.group s.cell x = s.cell k := by
    ext y
    constructor
    · rintro (rfl|⟨j,h,g⟩)
      · exact m
      rwa [← s.unique_cell h m]
    exact fun e => .inr ⟨k,m,e⟩
  exact Subtype.ext ((whole u).trans (whole v).symm)

theorem read (q : s.Label → Ink) (ok : Vertex.Proper s.quotient q) :
    Region.Paints G s.cell (q ∘ s.label) := by
  refine ⟨fun i x h y k => congrArg q (s.grouped.mpr (.inr ⟨i,h,k⟩)),?_⟩
  intro i j e away
  apply ok
  apply map_adj_apply' e
  intro h
  obtain ⟨k,d,f⟩ := (s.grouped.mp h).resolve_left e.ne
  exact away k d f

theorem descend (f : V → Ink) (p : Region.Paints G s.cell f) :
    ∃ q, Vertex.Proper s.quotient q ∧ q ∘ s.label = f := by
  have lift (x : s.Label) : ∃ v, s.label v = x := by
    obtain ⟨_,v,rfl⟩ := x
    exact ⟨v,rfl⟩
  choose v section_eq using lift
  let q := f ∘ v
  have point (x) : q (s.label x) = f x := by
    rcases s.grouped.mp (section_eq (s.label x)) with h|⟨i,u,w⟩
    · exact congrArg f h
    exact p.same i _ u _ w
  refine ⟨q,?_,funext point⟩
  rintro _ _ ⟨ne,x,y,e,rfl,rfl⟩
  rw [point,point]
  exact p.diff e fun k j t => ne (s.grouped.mpr (.inr ⟨k,j,t⟩))

end Strip

end
end FourColor.Augment.Local.Straight
