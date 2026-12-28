import MettapediaFourColor.StraightPoleEightSlots
import MettapediaFourColor.LocalPortTernaryAlternatingEight
import MettapediaFourColor.StraightPoleCrowdedWindow

/-!
# The two extremal rims already have repairs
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

open Station

theorem odd_alternation {f : Index 2 → Station} (h : Alternates f) (i : Index 2) :
    f i ≠ sixSite := by
  intro hi
  obtain ⟨step,a⟩ := h _ hi
  have b := (h _ a).2
  have c := (h _ b).2
  have w := (h _ c).2
  rw [show i+1+1+1+1+1+1+1+1 = i+1 from
    (show ∀ j : Index 2, j+1+1+1+1+1+1+1+1 = j+1 by decide) i] at w
  rw [step] at w
  contradiction

omit [Fintype W] in
theorem even_alternation (d : G.Dart) (alt : Alternates (n := 3) (rimStations R d))
    (six : G.degree d.snd = 6) :
    Marks alternatingEight (fun i => G.degree (petal R d (-i))) := by
  have start : rimStations R d (0 : Index 3) = sixSite := by
    unfold rimStations places
    rw [neg_zero]
    exact hex_iff.mpr six
  obtain ⟨a,u⟩ := alt _ start
  obtain ⟨b,v⟩ := alt _ u
  obtain ⟨c,w⟩ := alt _ v
  have e := (alt _ w).1
  refine ⟨1,?_⟩
  intro j hj
  fin_cases j <;> first | exact (sole_iff.mp a).1 | exact (sole_iff.mp b).1 |
    exact (sole_iff.mp c).1 | exact (sole_iff.mp e).1 | contradiction

variable (h : Guards R) (high : 7 ≤ G.degree a) (eq : saved G a = 40)
include geo h high eq

theorem open_seven (low : proceeds G a ≤ 0) (seven : G.degree a = 7) : False := by
  obtain ⟨x,e,big⟩ : Touch G a :=
    large_iff.mp (by have := eight_slots geo h high eq; omega)
  let d : G.Dart := ⟨(a,x),e⟩
  obtain ⟨num,alt⟩ := fail_alternates geo h high eq low d rfl (n := 2) seven
  have single : ¬JointAt G a := mt joint_iff.mpr (by omega)
  apply h.shut
  refine four_window geo d seven 0 ?_
  intro i hi _
  rw [zero_add]
  let z := places R d i
  have small : G.degree z ≤ 6 := by
    by_contra! hz
    have ne : z ≠ x := by
      intro ez
      have u : petal R d (-i) = petal R d (0 : Index 2) := ez
      have t := neg_eq_zero.mp (petal_injective R d geo.cyclic (n := 2) seven u)
      rw [t] at hi
      contradiction
    exact single ⟨z,x,ne,petal_adjacent R d _,hz,e,big⟩
  have no : G.degree z ≠ 6 := fun q => odd_alternation alt i (hex_iff.mpr q)
  have := geo.minimum_degree z
  change G.degree z = 5
  omega

theorem open_eight (low : proceeds G a ≤ 0) (eight : G.degree a = 8)
    (lone : ¬Touch G a) : False := by
  have small {v} (e : G.Adj a v) : G.degree v = 5 ∨ G.degree v = 6 := by
    have ub : G.degree v ≤ 6 := le_of_not_gt (fun big => lone ⟨v,e,big⟩)
    have := geo.minimum_degree v
    omega
  by_cases some : ∃ v, G.Adj a v ∧ G.degree v = 6
  · obtain ⟨x,e,six⟩ := some
    let d : G.Dart := ⟨(a,x),e⟩
    have alt := (fail_alternates geo h high eq low d rfl (n := 3) eight).2
    exact h.bad a high lone (marked_fit geo alternatingEight_order alternatingEight_repair
      d eight (fun _ => small (petal_adjacent R d _)) (even_alternation d alt six))
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  apply h.shut
  refine two_runs_window geo d eight 0 ?_
  intro i _ _
  have near : G.Adj a (petal R d (-(0+i))) := petal_adjacent R d _
  exact (small near).resolve_right (fun k => some ⟨_,near,k⟩)

end
end FourColor.Augment.Local.Straight.Surround
