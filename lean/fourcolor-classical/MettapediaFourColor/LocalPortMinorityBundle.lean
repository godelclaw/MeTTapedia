import MettapediaFourColor.LocalPortMinorityPositive

/-!
# Whole exterior witnesses in the two-panel decomposition

For each boundary word an actual class has as many proper fields
as this disjoint union has indices. A choice of bijection preserves
the whole boundary and the class. It makes no claim to intertwine
the individual Kempe moves.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

abbrev Bundle (b : Measure 10) (stop : Stalled b) (w : Rim) :=
  Σ k, Σ t, Fin (if Fits t k w then copies b stop k t else 0)

theorem count_bundle (b : Measure 10) (stop : Stalled b) (w : Rim) :
    Fintype.card (Bundle b stop w) = b.mass w := by
  simp only [Bundle,Fintype.card_sigma,Fintype.card_fin,positive_sum b stop]

theorem supported_iff (b : Measure 10) (stop : Stalled b) (w : Rim) :
    0 < b.mass w ↔ ∃ k t, 0 < copies b stop k t ∧ Fits t k w := by
  rw [← count_bundle b stop,Fintype.card_pos_iff]
  constructor
  · rintro ⟨k,t,d⟩
    have e := d.isLt
    split at e
    · exact ⟨k,t,by omega,by assumption⟩
    omega
  rintro ⟨k,t,pos,fit⟩
  exact ⟨k,t,0,by rwa [ite_eq_left fit]⟩

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  {p : W → Ink} {z : Fin 10 → W}

open scoped Classical in
def readings (H : SimpleGraph W) (p : W → Ink) (z : Fin 10 → W) (w : Rim) :=
  (Moment.slice H (Vertex.Route H p)).filter fun q => q ∘ z = w

theorem mem_readings {w : Rim} {q : W → Ink} :
    q ∈ readings H p z w ↔ Vertex.Proper H q ∧ Vertex.Route H p q ∧ q ∘ z = w := by
  simp [readings,Moment.slice,and_assoc]

def bundleEquiv (disk : PlanarCuts H z) (stop : Stalled (Measure.ofClass disk p)) (w : Rim) :
    Bundle _ stop w ≃ ↥(readings H p z w) :=
  Fintype.equivOfCardEq (by rw [count_bundle,Fintype.card_coe]; rfl)

theorem whole (disk : PlanarCuts H z) (stop : Stalled (Measure.ofClass disk p))
    (w : Rim) (d : Bundle _ stop w) :
    let q := (bundleEquiv disk stop w d).val
    Vertex.Proper H q ∧ Vertex.Route H p q ∧ q ∘ z = w :=
  mem_readings.mp (bundleEquiv disk stop w d).property

theorem universal_piece (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (stop : Stalled (Measure.ofClass disk p)) :
    ∃ k t, Fits t k (p ∘ z) ∧ ∀ w, Fits t k w →
      ∃ q, Vertex.Route H p q ∧ q ∘ z = w := by
  obtain ⟨k,t,live,fit⟩ := (supported_iff _ stop _).mp (Measure.initial disk ok)
  exact ⟨k,t,fit,fun w h => (Measure.positive disk ok).mp
    ((supported_iff _ stop w).mpr ⟨k,t,live,h⟩)⟩


end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
