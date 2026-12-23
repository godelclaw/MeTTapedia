import MettapediaFourColor.LocalPortCluster
import MettapediaFourColor.GeometricWheelIndependentHats

/-!
# An ordered shell around a wheel

A petal of degree d owns d − 4 boundary positions. It sees these
and the final position of the preceding petal. The last owned
position is the seam shared with the following petal. The numbering
runs opposite to the rotation at the centre.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]

structure Layout (n k : ℕ) where
  width : Index n → ℕ
  start : Index n → Fin k

namespace Layout
variable (L : Layout n k)

abbrev Owner := Σ i, Fin (L.width i)

def slot (i : Index n) (r : ℕ) := L.start i + (r : Fin k)
def place (j : L.Owner) := L.slot j.1 (j.2.val + 1)

structure Ordered : Prop where
  long : ∀ i : Fin k, i + 1 + 1 ≠ i
  positive : ∀ i, 0 < L.width i
  meet : ∀ i, L.slot i (L.width i) = L.start (i+1)
  exact_order : Function.Bijective L.place

theorem first (i) : L.slot i 0 = L.start i := by simp [slot]
theorem step (i r) : L.slot i (r+1) = L.slot i r + 1 := by
  simp only [slot,Nat.cast_add,Nat.cast_one,add_assoc]

theorem Ordered.covers {L : Layout n k} (h : L.Ordered) (j : Fin k) :
    ∃ i, ∃ t < L.width i, L.slot i t = j := by
  obtain ⟨⟨i,t⟩,eq⟩ := h.exact_order.surjective (j+1)
  refine ⟨i,t.val,t.isLt,add_right_cancel (b := (1:Fin k)) ?_⟩
  rw [← step]
  exact eq

def Joined (i : Index n) (j : Fin k) := ∃ t : Fin (L.width i + 1), L.slot i t.val = j

abbrev Good (w : Word k) (c : Ink) (x : Word (n + 5)) :=
  ∀ i : Index n, x i ≠ c ∧ x i ≠ x (i+1) ∧
    ∀ t : Fin (L.width i + 1), x i ≠ w (L.slot i t.val)

def Ready (w : Word k) := ∃ c x, L.Good w c x

/-- A set of chosen seams specified by the positions where petals start. -/
def Allowed (T : Set (Index n)) :=
  ∀ i, i ∈ T → i+1 ∈ T → L.width i ≠ 1

def Entry (T : Set (Index n)) (w : Word k) (a : Ink) :=
  ∀ j, w j = a ↔ ∃ i ∈ T, L.start i = j

def Solves (T : Set (Index n)) :=
  ∀ w, Proper w → ∀ a, L.Entry T w a → Reaches L.Ready w

section Shell
variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

def port (a : L.Owner) : EvenWheelBoundaryReading.Port R d (n := n) := by
  have room := profile a.1
  have range := a.2.isLt
  let t := L.width a.1 + 2 - a.2.val
  refine ⟨-a.1,⟨⟨t,?_⟩,?_,?_⟩⟩ <;> dsimp only [t] <;> omega

variable (ord : L.Ordered)

abbrev z (j : Fin k) :=
  boundary R d geo.cyclic degree geo.triangular
    (L.port d profile ((Equiv.ofBijective L.place ord.exact_order).symm j))

theorem separate : Function.Injective (L.z geo d degree profile ord) := by
  intro i j eq
  have e := boundary_injective R d geo.cyclic degree geo.triangular
    geo.triangle_facial geo.four_cycle_chord eq
  let E := Equiv.ofBijective L.place ord.exact_order
  have inject : Function.Injective (L.port d profile) := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have same : -a = -b := congrArg Sigma.fst h
    have v₁ : a = b := neg_injective same
    subst b
    have v₂ : L.width a + 2 - u.val = L.width a + 2 - v.val :=
      congrArg (fun y : EvenWheelBoundaryReading.Port R d (n := n) => y.2.val.val) h
    have v₃ : u = v := Fin.ext (by omega)
    rw [v₃]
  exact E.symm.injective (inject e)

abbrev point (i : Index n) (t : ℕ) :=
  (WheelNeighborhood.around R
    (EvenWheelBoundaryReading.base R d geo.cyclic degree geo.triangular (-i)) t).snd

theorem read_next (i : Index n) (r : ℕ) (lt : r < L.width i) :
    L.z geo d degree profile ord (L.slot i (r+1)) =
      point geo d degree i (L.width i + 2 - r) := by
  let E := Equiv.ofBijective L.place ord.exact_order
  change boundary R d geo.cyclic degree geo.triangular
    (L.port d profile (E.symm (E ⟨i,⟨r,lt⟩⟩))) = _
  rw [E.symm_apply_apply]
  rfl

theorem read_end (i : Index n) :
    L.z geo d degree profile ord (L.start (i+1)) = point geo d degree i 3 := by
  have room := ord.positive i
  rw [← ord.meet]
  have e := L.read_next geo d degree profile ord i (L.width i - 1) (by omega)
  rwa [show L.width i - 1 + 1 = L.width i by omega,
    show L.width i + 2 - (L.width i - 1) = 3 by omega] at e

theorem read_first (i : Index n) :
    L.z geo d degree profile ord (L.start i) = point geo d degree i (L.width i + 3) := by
  have e := last_seam R d geo.cyclic degree geo.triangular (-i)
  rw [profile] at e
  have f := L.read_end geo d degree profile ord (i-1)
  rw [sub_add_cancel] at f
  unfold point at f ⊢
  rw [neg_sub,sub_eq_neg_add] at f
  exact f.trans e.symm

theorem read (i : Index n) (r : ℕ) (le : r ≤ L.width i) :
    L.z geo d degree profile ord (L.slot i r) = point geo d degree i (L.width i + 3 - r) := by
  cases r with
  | zero => rw [first]; exact L.read_first geo d degree profile ord i
  | succ r =>
    rw [L.read_next geo d degree profile ord i r (by omega),
      show L.width i + 3 - (r+1) = L.width i + 2 - r by omega]

end Shell
end Layout
end
end FourColor.Augment.Local.Port.Wheel
