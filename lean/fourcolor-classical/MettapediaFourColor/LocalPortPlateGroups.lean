import MettapediaFourColor.LocalPortPlatePair

/-!
# Arbitrarily many groups of pentagons with uncovered cost below twelve
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  {s t : Finset W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Dual.Moment
open Pentads
open Pentads.Curvature
open Pentads.Curvature.Fringe (arena Reached tax Windows)
open Height.Flood (Fives)

variable [Fintype W]

/-- Count vertices in components of fives containing no edge in two triangles of fives. -/
def missed (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter fun x => ¬ ∃ t, x ∈ t ∧ t ⊆ Fives G ∧
    Pentads.Curvature.Together G t ∧ ∃ i ∈ t, Twins G i

theorem Stalled.outside (a : Stalled R s) (geo : WheelGeometricDomain.Data R) :
    tax G s ⊆ missed G := by
  intro x mx
  obtain ⟨all,five,no⟩ := Finset.mem_filter.mp mx
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨all,five⟩,?_⟩
  rintro ⟨t,m,sub,k,i,mi,b⟩
  have inside := a.together k (fun _ n => (Finset.mem_filter.mp (sub n)).2)
    ⟨i,mi,a.twins geo b⟩
  have singleton : t ⊆ {x} := by
    refine k _ ⟨x,m,Finset.mem_singleton_self _⟩ ?_
    intro v hv u hu e
    rw [Finset.mem_singleton.mp hv] at e
    exact (no ⟨u,mem_spokesIn.mpr ⟨inside hu,e⟩⟩).elim
  have eq := Finset.mem_singleton.mp (singleton mi)
  subst i
  obtain ⟨_,y,_,_,e,_,_,_,_,_,d,_⟩ := b
  exact no ⟨y,mem_spokesIn.mpr ⟨a.five (inside m) d e.symm,e⟩⟩

theorem cover_groups (geo : WheelGeometricDomain.Data R) (few : (missed G).card < 12) :
    ∃ s, Program R s ∧ (tax G s).card < 12 := by
  obtain ⟨s,w,a⟩ := maximal_program R
  exact ⟨s,w,lt_of_le_of_lt (Finset.card_le_card (a.outside geo)) few⟩

/-- A more permissive geometric test also allows propagation through
degree-six and degree-seven vertices between different marked groups. -/
def centresOfPairs (G : SimpleGraph W) [G.LocallyFinite] := Finset.univ.filter (Twins G)

theorem Stalled.propagate (a : Stalled R s) (u : t ⊆ s) : arena R t ⊆ s := by
  intro x m
  apply a.fixed
  rw [Fringe.in_arena] at m ⊢
  induction m with
  | start h => exact .start (u h)
  | five d e _ ih => exact .five d e ih
  | six d e b n _ _ i j => exact .six d e b n i j
  | seven h l _ _ _ i j k => exact .seven h l i j k
  | petal f d e _ ih => exact .petal f d e ih

theorem cover_pairs (geo : WheelGeometricDomain.Data R)
    (few : (tax G (arena R (centresOfPairs G))).card < 12) :
    ∃ s, Program R s ∧ (tax G s).card < 12 := by
  obtain ⟨s,w,a⟩ := maximal_program R
  have m : centresOfPairs G ⊆ s := fun _ h => a.twins geo (Finset.mem_filter.mp h).2
  exact ⟨s,w,lt_of_le_of_lt (Finset.card_le_card (Fringe.tax_mono (a.propagate m))) few⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
