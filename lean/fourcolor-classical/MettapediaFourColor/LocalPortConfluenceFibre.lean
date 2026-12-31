import MettapediaFourColor.LocalPortConfluenceCount

/-!
# Finite fibres of complete fields on a fixed exterior
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096


noncomputable section
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] [DecidableEq W]

abbrev Fibre (P : (W → Ink) → Prop) (G : SimpleGraph W) (x y : W) :=
  {p : W → Ink // Defect G x y p ∧ P p}

abbrev Sources (P : (W → Ink) → Prop) (G : SimpleGraph W) (h p a b q : W) :=
  (Fibre P G h p ⊕ Fibre P G a b) ⊕ Fibre P G h q

theorem measure (P : (W → Ink) → Prop) (G : SimpleGraph W) (x y : W) :
    Moment.count P G x y = Fintype.card (Fibre P G x y) := by
  rw [Moment.count,Fintype.card_subtype]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem split_iff (P : (W → Ink) → Prop) (G : SimpleGraph W) (h p a b q v : W) :
    Nonempty (Sources P G h p a b q ≃ Fibre P G h v) ↔
      Moment.count P G h v = Moment.count P G h p +
        Moment.count P G a b + Moment.count P G h q := by
  unfold Sources
  rw [← Fintype.card_eq, Fintype.card_sum, Fintype.card_sum,
    measure, measure, measure, measure]
  omega

end
end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
