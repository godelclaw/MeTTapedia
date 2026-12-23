import MettapediaFourColor.LocalPortTieSolve
import MettapediaFourColor.LocalPortFanRestore
import MettapediaFourColor.LocalPortMomentMass
import MettapediaFourColor.LocalPortPalette

/-!
# An open wheel with three retained petals

Remove the hub and the first n + 2 petals. The boundary has n + 3
seams followed by three retained petals. The first of those three
will act as the hinge for the second contraction.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}

def hinge (n : ℕ) : Index n := ⟨n + 2,by omega⟩

theorem turnTip (n : ℕ) : hinge n + 1 = tip n :=
  Fin.ext (advance _ (by simp [hinge]))

def cut (x : V) (P : Index n → V) (v : V) :=
  v = x ∨ ∃ i : Index n, i.val < n + 2 ∧ v = P i

def ring (P Y : Index n → V) (i : Fin (n + 6)) :=
  if i.val ≤ n + 2 then Y i.val else P (i.val - 1 : ℕ)

theorem early (P Y : Index n → V) (i : ℕ) (l : i ≤ n + 2) :
    ring P Y (slot n i) = Y i := by
  rw [ring,index _ (by omega),ite_eq_left l]

theorem atR (P Y : Index n → V) : ring P Y (slot n (n + 3)) = P (hinge n) := by
  rw [ring,index _ (by omega),ite_eq_right (by omega)]
  exact congrArg P (Fin.ext (Nat.mod_eq_of_lt (by omega)))

theorem atB (P Y : Index n → V) : ring P Y (slot n (n + 4)) = P (tip n) := by
  rw [ring,index _ (by omega),ite_eq_right (by omega)]
  exact congrArg P (Fin.ext (Nat.mod_eq_of_lt (by omega)))

theorem atL (P Y : Index n → V) : ring P Y (slot n (n + 5)) = P (root n) := by
  rw [ring,index _ (by omega),ite_eq_right (by omega)]
  exact congrArg P (Fin.ext (Nat.mod_eq_of_lt (by omega)))

structure Row (G : SimpleGraph V) (x : V) (P Y : Index n → V) : Prop
    extends Frame G x P Y where
  cover : ∀ ⦃v⦄, G.Adj x v → ∃ i, P i = v
  chord : ∀ {i j}, G.Adj (P i) (P j) → j = i + 1 ∨ i = j + 1
  five : ∀ i : Index n, i.val < n + 2 → Thin G x P Y i

namespace Row
variable (b : Row G x P Y)
include b

theorem spokeOff {i : Index n} (t : n + 2 ≤ i.val) : ¬cut x P (P i) := by
  rintro (e|⟨j,l,e⟩)
  · exact (b.spoke _).ne e.symm
  have := congrArg Fin.val (b.petals e)
  omega

theorem seamOff (i) : ¬cut x P (Y i) := by
  rintro (e|⟨j,_,e⟩)
  · exact b.outer i (.inl e)
  exact b.outer i (.inr (e.symm ▸ b.spoke j))

theorem out (i : Fin (n + 6)) : ¬cut x P (ring P Y i) := by
  rw [ring]
  split
  · exact b.seamOff _
  apply b.spokeOff
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega

theorem unique : Function.Injective (ring P Y) := by
  have far (i j) : Y i ≠ P j :=
    fun e => b.outer i (.inr (e.symm ▸ b.spoke j))
  intro i j
  unfold ring
  split <;> split
  · intro eq
    have := congrArg Fin.val (b.seams eq)
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  · exact fun eq => False.elim (far _ _ eq)
  · exact fun eq => False.elim (far _ _ eq.symm)
  intro eq
  have := congrArg Fin.val (b.petals eq)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

end Row

theorem fromDegrees [Finite V] [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (five : ∀ i : Index n, i.val < n + 2 → G.degree (petal R d i) = 5) :
    Row G d.fst (petal R d) (before geo d deg) :=
  ⟨read geo d deg,fun {_} e => WheelNeighborhood.covers R d geo.cyclic deg e,
    fun {_ _} a => (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial _ _).mp a,
    fun i hi => thin geo d deg _ (five i hi)⟩

end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
