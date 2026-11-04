import MettapediaFourColor.CylinderSites
import MettapediaFourColor.FiniteAntiprism

/-!
# Four supplied fan fillings on an arbitrarily long cylinder

The six-column cylinder has twelve degree-five end vertices and only
degree-six vertices elsewhere. Two independent fillings at either end
cancel all odd degrees. Their positions are fixed geometrically; neither
colourings nor successful repair choices are premises.
-/

namespace FourColor.FiniteCylinder
open Equiv Equiv.Perm CylinderDarts FanHoleSite FanHoleBatch EulerianSphere
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSpliceConstructor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev Column := Fin 6
def cycle : Perm Column := FiniteAntiprism.cycle 1
theorem no_fixed (i : Column) : cycle i ≠ i := FiniteAntiprism.no_fixed 1 i
theorem no_two (i : Column) : cycle (cycle i) ≠ i := FiniteAntiprism.no_two 1 i
theorem cyclic (i j : Column) : cycle.SameCycle i j := FiniteAntiprism.cyclic 1 i j

@[simp] theorem cycle_zero : cycle 0 = 1 := rfl
@[simp] theorem cycle_three : cycle 3 = 4 := rfl
@[simp] theorem cycle_one : cycle 1 = 2 := rfl
@[simp] theorem cycle_four : cycle 4 = 5 := rfl
@[simp] theorem previous_zero : cycle.symm 0 = 5 := rfl
@[simp] theorem previous_three : cycle.symm 3 = 2 := rfl
@[simp] theorem previous_one : cycle.symm 1 = 0 := rfl
@[simp] theorem previous_four : cycle.symm 4 = 3 := rfl

def system (k : ℕ) := CylinderDarts.system k cycle 0 no_fixed
def graph (k : ℕ) := rotationPrimalGraph (system k)
def rotation (k : ℕ) := GoertzelV24RotationSystemPrimalGraphBacking.graphData (system k)
  (CylinderDarts.simple k cycle 0 no_fixed no_two)

theorem native_geometry (k : ℕ) : Geometry (system k) := CylinderDarts.geometry k cycle 0 no_fixed cyclic
theorem sphere (k : ℕ) : SphericalSixStarSupply.Sphere (graph k) (rotation k) :=
  CylinderDarts.simple_sphere k cycle 0 no_fixed cyclic no_two

theorem vertices (k : ℕ) : Fintype.card (Vertex k Column) = 6*k+14 := by
  simp [Vertex,Row,Column]
  omega

theorem minimum_five (k : ℕ) (v : Vertex k Column) : 5 ≤ (graph k).degree v := by
  unfold graph
  rw [← SimpleSphericalBacking.degree (system k) (CylinderDarts.simple k cycle 0 no_fixed no_two)]
  exact CylinderDarts.minimum_five k cycle 0 no_fixed (by simp [Column]) v

def sites (k : ℕ) : Fin 4 → Site (system k)
  | 0 => topSite k cycle 0 no_fixed cyclic no_two 0
  | 1 => topSite k cycle 0 no_fixed cyclic no_two 3
  | 2 => bottomSite k cycle 0 no_fixed cyclic no_two 1
  | 3 => bottomSite k cycle 0 no_fixed cyclic no_two 4

def hub (k : ℕ) : Fin 4 → Vertex k Column
  | 0 => .inl (0,0)
  | 1 => .inl (0,3)
  | 2 => .inl (Fin.last (k+1),1)
  | 3 => .inl (Fin.last (k+1),4)

theorem site_hub (k : ℕ) (i : Fin 4) : (sites k i).hub = hub k i := by
  fin_cases i <;> simp [sites,hub,topSite_hub,bottomSite_hub]

theorem independent (k : ℕ) : Independent (system k) (sites k) := by
  intro i j different
  constructor
  · rw [site_hub,site_hub]
    fin_cases i <;> fin_cases j <;> simp_all [hub,Fin.ext_iff]
  · rw [site_hub,site_hub]
    rintro ⟨d,first,second⟩
    change source k cycle d = hub k i at first
    change source k cycle (flip k cycle d) = hub k j at second
    rw [reverse_source_target] at second
    fin_cases i <;> fin_cases j
    all_goals try exact False.elim (different rfl)
    all_goals simp only [hub] at first second
    all_goals first |
      obtain ⟨p,rfl⟩ := (top_source_iff k cycle _ d).mp first |
      obtain ⟨p,rfl⟩ := (bottom_source_iff k cycle _ d).mp first
    all_goals fin_cases p
    all_goals simp [source,face,topStar,bottomStar] at second
    all_goals simp [-Fin.val_eq_zero_iff,lower,upper,Fin.ext_iff] at second
    all_goals omega

theorem cancel (k : ℕ) : Cancel (sites k) := by
  intro v kept
  have k0 := kept 0
  have k1 := kept 1
  have k2 := kept 2
  have k3 := kept 3
  simp only [site_hub,hub] at k0 k1 k2 k3
  rw [Fin.sum_univ_four]
  simp only [sites,topSite_contribution,bottomSite_contribution]
  rcases v with ⟨r,i⟩ | pole
  · change (degree (CylinderDarts.system k cycle 0 no_fixed) (.inl (r,i)) + _) % 2 = 0
    rw [row_degree]
    by_cases zero : r = 0
    · subst r
      fin_cases i <;> simp_all [-Fin.val_eq_zero_iff,Fin.ext_iff]
    · by_cases last : r = Fin.last (k+1)
      · subst r
        fin_cases i <;> simp_all [-Fin.val_eq_zero_iff,Fin.ext_iff]
      · fin_cases i <;> simp [zero,last,Ne.symm zero,Ne.symm last]
  · change (degree (CylinderDarts.system k cycle 0 no_fixed) (.inr pole) + _) % 2 = 0
    rw [degree_pole]
    cases pole <;> simp [Column]

theorem supplied_output (k : ℕ) : Nonempty (Output (system k) (sites k)) :=
  output_exists _ _ (native_geometry k) (independent k) (cancel k)

theorem four_colourable (k : ℕ) : (graph k).Colorable 4 :=
  FanHoleBatch.four_colourable _ (native_geometry k) _ (independent k) (cancel k)

theorem exact_reduction (k : ℕ) :
    ∃ out : Output (system k) (sites k), Fintype.card out.rotation.D = 36*k+48 ∧
      Fintype.card out.rotation.D + 24 = Fintype.card (system k).D := by
  obtain ⟨out⟩ := supplied_output k
  have drop := out.darts
  simp only [Fintype.card_fin] at drop
  have before := dart_count k cycle 0 no_fixed
  change Fintype.card (system k).D = 6*(k+2)*6 at before
  exact ⟨out,by omega,drop⟩

/-- The geometric family has unbounded order while using four native sites. -/
theorem unbounded_supplied_reduction (bound : ℕ) :
    ∃ k, bound < Fintype.card (Vertex k Column) ∧
      ∃ out : Output (system k) (sites k),
        Fintype.card out.rotation.D < Fintype.card (system k).D := by
  obtain ⟨out⟩ := supplied_output bound
  refine ⟨bound,?_,out,out.strict_darts⟩
  rw [vertices]
  omega

end
end FourColor.FiniteCylinder
