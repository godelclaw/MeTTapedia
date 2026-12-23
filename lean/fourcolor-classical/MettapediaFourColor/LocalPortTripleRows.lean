import MettapediaFourColor.LocalPortTripleSeven
import MettapediaFourColor.LocalPortMomentDisk
import MettapediaFourColor.LocalPortFanFrame

/-!
# A path of three consecutive petals in the rotation system

Read the spokes J in positive order. The exposed cycle, read
outwards from the removed path J₂,J₁,J₀, is
h,J₃,Y₃,Y₂,Y₁,Y₀,J₆. Each Y is the seam before its spoke.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}

abbrev sites (h : W) (J Y : Fin 7 → W) : Fin 7 → W :=
  ![h,J 3,Y 3,Y 2,Y 1,Y 0,J 6]

abbrev around (h : W) (J Y : Fin 7 → W) (i : Fin 7) : Fin 5 → W :=
  ![J (i-1),h,J (i+1),Y (i+1),Y i]

structure Rows (R : Data G) (h : W) (J Y : Fin 7 → W) : Prop where
  wheel : Fan.Frame (n := 2) G h J Y
  cover : ∀ ⦃j⦄, G.Adj h j → ∃ i, J i = j
  rims : ∀ i : Fin 7, i.val < 3 → RimAt R (J i) (around h J Y i)

theorem read_row [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (d : G.Dart) (deg : G.degree d.fst = 7)
    (five : ∀ i : Fin 7, i.val < 3 → G.degree (petal (n := 2) R d i) = 5) :
    Rows R d.fst (petal (n := 2) R d) (Fan.before (n := 2) geo d deg) := by
  refine ⟨Fan.read geo d deg,fun {_} a => WheelNeighborhood.covers R d geo.cyclic deg a,?_⟩
  intro i l
  let edge := EvenWheelBoundaryReading.base (n := 2) R d geo.cyclic deg geo.triangular i
  have deg' : G.degree edge.fst = 5 := five i l
  let r (j : Fin 5) := (WheelNeighborhood.around R edge j.val).snd
  have corner (j : Fin 5) : Corner R (petal R d i) (r j) (r (j+1)) := by
    have e := WheelNeighborhood.corner R edge geo.cyclic deg' (by decide) j
    rw [show WheelNeighborhood.next (by decide : 0 < 5) j = j+1 from
      by fin_cases j <;> rfl] at e
    exact e
  have zero : r 0 = petal R d (i+1) := by
    simp only [r,Fin.val_zero,WheelNeighborhood.around,pow_zero,Equiv.Perm.one_apply]
    rfl
  have one : r 1 = d.fst := by
    have a : Corner R (petal R d i) (r 0) (r 1) := corner 0
    rw [zero] at a
    exact corner_right_unique a (Corner.rotate _ geo.triangular
      (hub_corner R d geo.cyclic deg i))
  have two : r 2 = petal R d (i-1) := around_two R d geo.cyclic deg geo.triangular i
  have three : r 3 = Fan.before geo d deg i := by
    simp only [Fan.before,GeometricWheelIndependentHats.seam,WheelHatReading.hat,
      WheelHatReading.port,boundary,sub_add_cancel]
    rfl
  have four : r 4 = Fan.before geo d deg (i+1) := by
    have e := last_seam R d geo.cyclic deg geo.triangular i
    rw [five i l] at e
    rw [Fan.before,add_sub_cancel_right]
    exact e
  have eq : around d.fst (petal R d) (Fan.before geo d deg) i =
      fun j : Fin 5 => r (2-j) := by
    funext j
    fin_cases j
    exacts [two.symm,one.symm,zero.symm,four.symm,three.symm]
  rw [eq]
  constructor
  · intro j k a
    have b : (2 : Fin 5)-j = 2-k :=
      WheelNeighborhood.neighbor_injective R edge geo.cyclic deg' (by decide) a
    exact sub_right_inj.mp b
  · intro v adj
    obtain ⟨j,e⟩ := WheelNeighborhood.covers R edge geo.cyclic deg' adj
    exact ⟨2-j,by rw [sub_sub_cancel]; exact e⟩
  intro j
  have e := corner (2-(j+1))
  rwa [show (2 : Fin 5) - (j+1) + 1 = 2-j by fin_cases j <;> rfl] at e

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
