import MettapediaFourColor.LocalPortSwirlOrbit
import MettapediaFourColor.LocalPortSpinNormal
import MettapediaFourColor.LocalPortTriadMoments

/-!
# Normalising genuine openings on the five neighbours
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}


def word (t : Time) : Pt → Ink := Spin.Mix.names (tick t) ∘ raw t
def position (t : Time) : Fin 5 := Fin.ofNat 5 (3 * t.val)
def field (t : Time) := extend (0 : Pt) (word t)

theorem at_zero (u : Pt) : source.Adj 0 u ↔ Rim u := by
  constructor
  · rintro ⟨ne,h|h|h|h⟩
    · exact ((clear_edge (fun _ m => List.mem_append_left _ m) h).2.1 rfl).elim
    · have k : wire options 0 u :=
        h.elim (fun t => allows _ t) (fun t => (allows _ t).symm)
      exact ((clear_edge (fun _ m => List.mem_append_right _ m) k).2.1 rfl).elim
    · exact h.2
    · exact (ne h.1.symm).elim
  · intro h
    exact ⟨fun e => by subst u; exact (by decide +kernel : ¬ onRim 0) ((rim_iff _).mp h),
      .inr (.inr (.inl ⟨rfl,h⟩))⟩

set_option maxRecDepth 8192 in
theorem rim_order : ∀ i j, (wire core (site i) (site j) ∨ wire chosen (site i) (site j)) ↔
    j = i + 1 ∨ i = j + 1 := by decide +kernel

theorem on_edge : ∀ i j, source.Adj (site i) (site j) ↔ j = i + 1 ∨ i = j + 1 := by
  have hn : ∀ i, site i ≠ 0 := by decide +kernel
  have sep : ∀ i j, j = i + 1 ∨ i = j + 1 → site i ≠ site j := by decide +kernel
  intro i j
  constructor
  · rintro ⟨_,h|h|h|h⟩
    · exact (rim_order i j).mp (.inl h)
    · exact (rim_order i j).mp (.inr h)
    · exact (hn i h.1).elim
    · exact (hn j h.1).elim
  intro h
  exact ⟨sep _ _ h,((rim_order i j).mpr h).imp id Or.inl⟩

theorem circle : Ring source 0 site :=
  ⟨fun i => (at_zero _).mpr ⟨i,rfl⟩,fun i => (on_edge i (i+1)).mpr (.inl rfl),
    fun _ e => (at_zero _).mp e⟩

theorem order : Blink.Cyclic source site := fun i j => (on_edge i j).mp

theorem normalized : ∀ t, Triad.Fits site (word t) (position t) := by
  unfold Triad.Fits
  decide +kernel

theorem input (t : Time) : Input source 0 site (position t) (word t) :=
  ⟨fun _ _ h e => ((InOrbit.stays (p := raw t) ⟨t,rfl⟩).2 limits).1 h
    ((Spin.Mix.names (tick t)).injective e),normalized t⟩

theorem sums (t : Time) : Conserves source (field t) := (input t).sums circle order

end
end FourColor.Augment.Local.Port.Vertex.Swirl
