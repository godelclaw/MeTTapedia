import MettapediaFourColor.LocalCore

/-! # Minimum deficiency with a tie-break on compulsory edges -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2}

structure Least (G : SimpleGraph V) (p : V → F2) : Prop where
  good : Good G p
  lower : ∀ q, Good G q → deficit G p ≤ deficit G q
  tie : ∀ q, Good G q → deficit G q = deficit G p → size (req G p) ≤ size (req G q)

theorem least_exists (g : ∃ r, Good G r) : ∃ p, Least G p := by
  let A := Finset.univ.filter (Good G)
  obtain ⟨r,h⟩ := g
  obtain ⟨q,a,l⟩ := A.exists_min_image (deficit G)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let B := A.filter fun p => deficit G p = deficit G q
  obtain ⟨p,b,j⟩ := B.exists_min_image (fun p => size (req G p)) ⟨q,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨t,k⟩ := Finset.mem_filter.mp b
  exact ⟨p,(Finset.mem_filter.mp t).2,fun u y =>
    k.trans_le (l u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)),
    fun u y e => j u (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,y⟩,e.trans k⟩)⟩

theorem Least.block (a : Least G p) (b : Good G q) :
    released G q p + loss G q p ≤ released G p q + loss G p q ∧
    (released G q p + loss G q p = released G p q + loss G p q →
      released G p q ≤ released G q p) := by
  have i := a.lower q b
  have j := accounting a.good b
  refine ⟨by omega,fun e => ?_⟩
  have l := a.tie q b (by omega)
  have := delta (req G p) (req G q)
  unfold released at *
  omega

end
end FourColor.Augment.Local
