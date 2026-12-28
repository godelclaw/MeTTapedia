import MettapediaFourColor.StraightPoleSoleTurn
import MettapediaFourColor.LocalPortArcMiddle

/-!
# The two extra pentagons are on the same side
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

def SameWings (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ a b x y t u, G.Adj a b ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧
    G.Adj b y ∧ x ≠ y ∧ G.Adj a t ∧ G.Adj x t ∧ G.Adj b u ∧ G.Adj x u ∧
    G.degree a = 7 ∧ G.degree b = 7 ∧ G.degree x = 5 ∧ G.degree y = 5 ∧
    G.degree t = 5 ∧ G.degree u = 5

def Facing (geo : WheelGeometricDomain.Data R) :=
  ∃ (d : G.Dart) (num : G.degree d.fst = 0 + 5),
    (∀ i : Index 0, i ≠ Arc.last 0 → G.degree (places R d i) = runFive.width i + 4) ∧
    G.degree (seam R geo d num (-2)) = 5

variable (d : G.Dart) (hub : G.degree d.fst = 0 + 5)
local notation "P" => (fun i : Index 0 => places R d i)

include hub in
theorem facing_edge (ay : G.Adj (P 1) y) (by' : G.Adj (P 2) y) (ne : d.fst ≠ y)
    (at' : G.Adj (P 1) t) (xt : G.Adj d.fst t) (bu : G.Adj (P 2) u) (xu : G.Adj d.fst u)
    (da : G.degree (P 1) = 7) (db : G.degree (P 2) = 7)
    (dy : G.degree y = 5) (dt : G.degree t = 5) (du : G.degree u = 5) :
    Facing geo := by
  have adj (j : Index 0) : G.Adj d.fst (P j) := petal_adjacent R d _
  have con (j : Index 0) : G.Adj (P j) (P (j+1)) := places_adj geo d hub j
  have inj : Function.Injective P := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic hub e)
  have nt : P 2 ≠ t := fun e => by rw [← e,db] at dt; contradiction
  have nu : P 1 ≠ u := fun e => by rw [← e,da] at du; contradiction
  have l : P 0 = t := second_side geo (adj 1) (adj 2) (con 1)
    (adj 0) (con 0).symm xt at' (mt (@inj 2 0) (by decide)) nt
  have r : P 3 = u := second_side geo (adj 2) (adj 1) (con 1).symm
    (adj 3) (con 2) xu bu (mt (@inj 1 3) (by decide)) nu
  refine ⟨d,hub,?_,outside_five geo d hub 2 ay by' ne dy⟩
  have d0 : G.degree (P 0) = 5 := l.symm ▸ dt
  have d3 : G.degree (P 3) = 5 := r.symm ▸ du
  intro i hi
  fin_cases i <;> first | exact d0 | exact da | exact db | exact d3 | exact False.elim (hi rfl)

include geo in
theorem face_wings (hit : SameWings G) : Facing geo := by
  obtain ⟨a,b,x,y,t,u,ab,ax,bx,ay,by',ne,at',xt,bu,xu,da,db,dx,dy,dt,du⟩ := hit
  obtain ⟨e,rfl,rfl⟩ := present_five geo ax.symm dx
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 0 + 5) dx bx.symm
  have num : G.degree e.fst = 0 + 5 := dx
  rcases (petal_edge_iff R e geo.cyclic num geo.triangular geo.triangle_facial _ _).mp ab with h|h
  · have eq : i = 0 := by rw [h]; decide
    clear h
    subst i
    let j := R.vertexRotation e
    have fst : j.fst = e.fst := R.vertexRotation_fst e
    have l : places R j (1 : Index 0) = petal R e (0 : Index 0) := by
      change ((R.vertexRotation ^ (4 : ℕ)) (R.vertexRotation e)).snd =
        ((R.vertexRotation ^ (0 : ℕ)) e).snd
      rw [← Equiv.Perm.mul_apply,← pow_succ,pow_zero,show 4+1 = G.degree e.fst from dx.symm,
        FacialStarCompletion.pow_degree R geo.cyclic e]
      rfl
    have r : places R j (2 : Index 0) = places R e (1 : Index 0) := by
      change ((R.vertexRotation ^ (3 : ℕ)) (R.vertexRotation e)).snd =
        ((R.vertexRotation ^ (4 : ℕ)) e).snd
      rw [← Equiv.Perm.mul_apply,← pow_succ]
    refine facing_edge geo j (fst.symm ▸ num) (y := y) (t := u) (u := t) ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ dy du dt
    · simp only [l]; exact by'
    · simp only [r]; exact ay
    · rw [fst]; exact ne
    · simp only [l]; exact bu
    · rw [fst]; exact xu
    · simp only [r]; exact at'
    · rw [fst]; exact xt
    · exact (congrArg (fun w => G.degree w) l).trans db
    · exact (congrArg (fun w => G.degree w) r).trans da
  have eq : i = -(2 : Index 0) := add_right_cancel (b := 1) (h.symm.trans (by decide))
  subst i
  exact facing_edge geo e num ay by' ne at' xt bu xu da db dy dt du

end
end FourColor.Augment.Local.Straight.Surround
