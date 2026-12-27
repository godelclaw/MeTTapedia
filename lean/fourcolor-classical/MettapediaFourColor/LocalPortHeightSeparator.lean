import MettapediaFourColor.LocalPortHeightWall

/-!
# The deficient vertices, their neighbours and all opposite pins
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {a : F2}
  {i j : V} {S R : Finset V}

theorem separator (h : Good G p) (bad : ¬ Budget G p 0) :
    ∃ a R, Wall G p a R ∧
      (plus p a R).card < (minus p a R).card + (pins G p a).card := by
  obtain ⟨a,S,free,side,small⟩ := fails h bad
  let T := neighbours G p S
  let B := pins G p a
  let R := S ∪ T ∪ B
  have t (v) : v ∈ T → p v = a := by
    intro m
    obtain ⟨_,i,b,e⟩ := Finset.mem_filter.mp m
    exact (show ∀ x y z : F2, x ≠ z → x ≠ y → y = z by decide +kernel)
      _ _ _ (side _ b) (unequal (free b) e)
  have f (v) (m : v ∈ B) : p v = a ∧ v ∉ loose G p :=
    (Finset.mem_filter.mp m).2
  have w : Wall G p a R := by
    constructor
    · intro v n
      simp only [R,Finset.mem_union]
      exact ⟨fun m => m.elim (fun l => l.elim (fun u => (n (free u)).elim) (t v))
        (fun u => (f v u).1),fun e => .inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,n⟩)⟩
    intro i j e r n
    simp only [R,Finset.mem_union] at r n
    rcases r with (s|s)|s
    · exfalso
      by_cases k : j ∈ loose G p
      · exact n (.inl (.inr (Finset.mem_filter.mpr ⟨k,i,s,e⟩)))
      have q := (show ∀ x y z : F2, x ≠ z → x ≠ y → y = z by decide +kernel)
        _ _ _ (side _ s) (unequal (free s) e)
      exact n (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,k⟩))
    · exact t i s
    exact (f i s).1
  have u : plus p a R ⊆ T ∪ B := by
    intro v m
    obtain ⟨r,k⟩ := Finset.mem_filter.mp m
    simp only [R,Finset.mem_union] at r ⊢
    exact r.elim (fun l => .inl (l.resolve_left fun z => side v z k)) .inr
  have l : S ⊆ minus p a R := fun i s => Finset.mem_filter.mpr
    ⟨Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl s))),side i s⟩
  refine ⟨a,R,w,?_⟩
  have z := (Finset.card_le_card u).trans (Finset.card_union_le _ _)
  have k := Finset.card_le_card l
  change T.card < S.card at small
  change _ < _ + B.card
  omega

theorem Wall.crossing (t : Wall G p a R) (i j : V) (e : G.Adj i j) (u : i ∈ R)
    (v : j ∉ R) : ¬ (req G p).Adj i j := by
  intro b
  have pj := b.2.symm.trans (t.out i j e u v)
  exact v ((t.fixed j fun l => avail.mp l i b.symm).mpr pj)

end Fence

end
end FourColor.Augment.Local.Port.Height
