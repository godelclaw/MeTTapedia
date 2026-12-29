import MettapediaFourColor.LocalPortPlateFanReach
import MettapediaFourColor.LocalPortVacancySweep

/-!
# A coverage test using only degrees, incidence and rotation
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
open Pentads Pentads.Curvature
open Pentads.Curvature.Fringe (arena Reached tax Windows)
open Height.Flood (Fives)
variable [Fintype W]

def anchors (R : Data G) :=
  (Fives G).filter fun x => Twins G x ∨ Beside R x

/-- Count the fives outside all nontrivial components containing an anchor. -/
def outstanding (R : Data G) :=
  (Fives G).filter fun x => ¬ ∃ t, x ∈ t ∧ t ⊆ Fives G ∧ 2 ≤ t.card ∧
    Pentads.Curvature.Together G t ∧ ∃ i ∈ t, i ∈ anchors R

theorem arena_five (x y : W) (m : y ∈ arena R s) (d : G.degree x = 5)
    (e : G.Adj x y) : x ∈ arena R s :=
  (Reached.five d e (Fringe.in_arena.mp m)).mem

theorem due_of_closed (base : anchors R ⊆ s) (done : Vacancy.Closed G s) :
    tax G s ⊆ outstanding R := by
  intro x mx
  obtain ⟨all,d,n⟩ := Finset.mem_filter.mp mx
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨all,d⟩,?_⟩
  rintro ⟨t,m,l,two,k,i,mi,b⟩
  have inside : t ⊆ s :=
    k _ ⟨i,mi,base b⟩ fun q h j u e =>
      done q h j (Finset.mem_filter.mp (l u)).2 e.symm
  have small : t ⊆ {x} := by
    refine k _ ⟨x,m,Finset.mem_singleton_self _⟩ ?_
    intro v hv u hu e
    rw [Finset.mem_singleton.mp hv] at e
    exact (n ⟨u,mem_spokesIn.mpr ⟨inside hu,e⟩⟩).elim
  have le := Finset.card_le_card small
  rw [Finset.card_singleton] at le
  omega

theorem due : tax G (arena R (anchors R)) ⊆ outstanding R :=
  due_of_closed (fun _ m => (Reached.start m).mem)
    (fun q h j d e => arena_five j q h d e)

theorem anchors_served (geo : WheelGeometricDomain.Data R) :
    ∀ x ∈ anchors R, Served R (anchors R) x := by
  intro x m
  have b : contact R x := (Finset.mem_filter.mp m).2.elim
    (twin_contact geo) (beside_contact geo)
  obtain ⟨P,z,w,h,i,e⟩ := b
  exact ⟨P,z,h.absorbs geo w fun _ n => (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2,
    i,e⟩

theorem cover_fans (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
    (window : WindowsFor R) (w : Windows R) (c : G.Preconnected) (balance : Euler G)
    (few : (tax G (arena R (anchors R))).card < 12) : ∃ q, Vertex.Proper G q :=
  serve d cuts stars window w c balance (anchors_served d.geo) few

variable [DecidableEq W]

/-- Every exterior of the same geometrically chosen forest works.
The first field is supplied independently by the curvature argument. -/
theorem plan_forest (d : Triple.Atlas R) (w : Windows R) (c : G.Preconnected) (balance : Euler G)
    (few : (outstanding R).card < 12) :
    ∃ t, Vacancy.Grows G (anchors R) t ∧ Vacancy.Closed G t ∧
      (∃ p, Vertex.Proper (erase G (· ∈ t)) p) ∧
      ∀ p, Vertex.Proper (erase G (· ∈ t)) p →
        ∃ q, Vacancy.Sweep R (anchors R) t p q (t.card - (anchors R).card) := by
  obtain ⟨t,g,b⟩ := Vacancy.forest G (anchors R)
  have pay := lt_of_le_of_lt (Finset.card_le_card (due_of_closed g.sub b)) few
  exact ⟨t,g,b,Fringe.holes d.geo w c balance pay,fun _ => g.sweep d⟩

omit [DecidableEq W] in
theorem cover_components (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
    (window : WindowsFor R) (w : Windows R) (c : G.Preconnected) (balance : Euler G)
    (few : (outstanding R).card < 12) : ∃ q, Vertex.Proper G q := by
    classical
    obtain ⟨t,_,_,⟨p,h⟩,sweep⟩ := plan_forest d w c balance few
    obtain ⟨q,r⟩ := sweep p h
    exact finish d cuts stars window (anchors_served d.geo) (Finset.Subset.refl _) r.check.2.1

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
