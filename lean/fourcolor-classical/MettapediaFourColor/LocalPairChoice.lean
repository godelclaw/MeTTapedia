import MettapediaFourColor.LocalReleaseCuts

/-!
# Supplying both matchings for every admissible pair

When deficiency is two, any two exposable vertices on opposite sides
can be exposed together. A second matching can be chosen disjointly
after the first choice, even for an arbitrary optimal completion.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {D : Finset V} {x y : V}

theorem Core.expose_with_complement (g : Geometry G) (c : Core G p D)
    (r : deficit G p = 2) (hx : x ∈ D) (hy : y ∈ D) (sep : p x ≠ p y) :
    ∃ M B, State G M p ∧ (∀ i, Free M i ↔ i = x ∨ i = y) ∧ Full (G \ M) B := by
  classical
  obtain ⟨M,s,h,f⟩ := c.across hx hy sep
  have two := h.trans r
  have ne : x ≠ y := fun eq => sep (congrArg p eq)
  have incl : ({x,y} : Finset V) ⊆ Finset.univ.filter (Free M) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,f i hi⟩
  have eq := Finset.eq_of_subset_of_card_le incl
    (two.le.trans (Finset.card_pair ne).symm.le)
  obtain ⟨B,b⟩ := complementary_full g s two
  refine ⟨M,B,s,fun i => ?_,b⟩
  have t := Finset.ext_iff.mp eq i
  simpa using t.symm

end
end FourColor.Augment.Local
