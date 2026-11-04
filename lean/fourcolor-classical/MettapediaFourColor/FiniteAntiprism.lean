import MettapediaFourColor.AntiprismAlternatingSelection
import MettapediaFourColor.FiniteBipyramid

/-!
# Geometrically supplied reductions of unbounded minimum-five spheres

A capped antiprism has two cyclic rings and two poles. For every even
rim length at least six, ordinary index parity supplies an independent
family of pentagonal fillings whose joint output is Eulerian. No witness
of colourability or successful reduction is an input to the theorem.
-/

namespace FourColor.FiniteAntiprism

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking
open AntiprismDarts FanHoleBatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def cycle (n : ℕ) : Equiv.Perm (Fin (n+5)) := finRotate (n+5)

theorem no_fixed (n : ℕ) (i : Fin (n+5)) : cycle n i ≠ i := by
  simpa only [cycle,FiniteBipyramid.cycle,Nat.add_assoc] using
    FiniteBipyramid.no_fixed (n+2) i

theorem no_two (n : ℕ) (i : Fin (n+5)) : cycle n (cycle n i) ≠ i := by
  simpa only [cycle,FiniteBipyramid.cycle,Nat.add_assoc] using
    FiniteBipyramid.no_two (n+2) i

theorem cyclic (n : ℕ) (i j : Fin (n+5)) : (cycle n).SameCycle i j :=
  (isCycle_finRotate_of_le (by omega : 2 ≤ n+5)).sameCycle (no_fixed n i) (no_fixed n j)

def system (n : ℕ) := AntiprismDarts.system (cycle n) 0 (no_fixed n)

def graph (n : ℕ) : SimpleGraph (AntiprismDarts.Vertex (Fin (n+5))) :=
  rotationPrimalGraph (system n)

def rotation (n : ℕ) : SimpleGraphDartRotation.Data (graph n) :=
  graphData (system n) (AntiprismDarts.simple (cycle n) 0 (no_fixed n) (no_two n))

theorem sphere (n : ℕ) : SphericalSixStarSupply.Sphere (graph n) (rotation n) :=
  AntiprismDarts.simple_sphere (cycle n) 0 (no_fixed n) (cyclic n) (no_two n)

theorem native_geometry (n : ℕ) : EulerianSphere.Geometry (system n) :=
  AntiprismDarts.geometry (cycle n) 0 (no_fixed n) (cyclic n)

theorem vertices (n : ℕ) : Fintype.card (AntiprismDarts.Vertex (Fin (n+5))) = 2*n+12 := by
  simp [AntiprismDarts.Vertex]
  omega

theorem minimum_five (n : ℕ) (v : AntiprismDarts.Vertex (Fin (n+5))) :
    5 ≤ (graph n).degree v := by
  unfold graph
  rw [← SimpleSphericalBacking.degree (system n)
    (AntiprismDarts.simple (cycle n) 0 (no_fixed n) (no_two n))]
  exact AntiprismDarts.minimum_five (cycle n) 0 (no_fixed n) (by simp) v

def mark (n : ℕ) (i : Fin (n+5)) : Bool := decide (i.val % 2 = 1)

theorem mark_alternates (k : ℕ) (i : Fin ((2*k+1)+5)) :
    mark (2*k+1) (cycle (2*k+1) i) = !mark (2*k+1) i := by
  have next : ((cycle (2*k+1)) i).val = (i.val+1) % ((2*k+1)+5) := by
    simp [cycle,finRotate_apply,Fin.val_add,Fin.val_one]
  simp only [mark,next]
  have bound := i.isLt
  by_cases wrap : i.val+1 = (2*k+1)+5
  · have odd : i.val % 2 = 1 := by omega
    simp [wrap,odd]
  · have within : i.val+1 < (2*k+1)+5 := by omega
    rw [Nat.mod_eq_of_lt within]
    by_cases odd : i.val % 2 = 1
    · have after : (i.val+1) % 2 = 0 := by omega
      simp [odd,after]
    · have after : (i.val+1) % 2 = 1 := by omega
      simp [odd,after]

def sites (k : ℕ) := alternatingSites (cycle (2*k+1)) 0 (no_fixed (2*k+1))
  (cyclic (2*k+1)) (no_two (2*k+1)) (mark (2*k+1))

theorem selected_nonempty (k : ℕ) : Nonempty (Selected (mark (2*k+1))) :=
  ⟨⟨0,by simp [mark]⟩⟩

theorem supplied_output (k : ℕ) : Nonempty (Output (system (2*k+1)) (sites k)) :=
  alternating_output (cycle (2*k+1)) 0 (no_fixed (2*k+1)) (cyclic (2*k+1))
    (no_two (2*k+1)) (mark (2*k+1)) (mark_alternates k)
    (by simp only [Fintype.card_fin]; exact ⟨k+3,by omega⟩)

theorem supplied_strict_reduction (k : ℕ) :
    ∃ out : Output (system (2*k+1)) (sites k),
      Fintype.card out.rotation.D < Fintype.card (system (2*k+1)).D := by
  letI := selected_nonempty k
  obtain ⟨out⟩ := supplied_output k
  exact ⟨out,out.strict_darts _ _⟩

theorem four_colourable (k : ℕ) : (graph (2*k+1)).Colorable 4 :=
  alternating_four_colourable (cycle (2*k+1)) 0 (no_fixed (2*k+1)) (cyclic (2*k+1))
    (no_two (2*k+1)) (mark (2*k+1)) (mark_alternates k)
    (by simp only [Fintype.card_fin]; exact ⟨k+3,by omega⟩)

theorem unbounded_minimum_five (bound : ℕ) : ∃ k,
    bound < Fintype.card (AntiprismDarts.Vertex (Fin ((2*k+1)+5))) ∧
      (∀ v, 5 ≤ (graph (2*k+1)).degree v) ∧ (graph (2*k+1)).Colorable 4 := by
  refine ⟨bound,?_,minimum_five _,four_colourable _⟩
  rw [vertices]
  omega

end
end FourColor.FiniteAntiprism
