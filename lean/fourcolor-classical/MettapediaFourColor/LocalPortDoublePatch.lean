import MettapediaFourColor.LocalPortTiePatch
import MettapediaFourColor.LocalPortRegionFamily

/-!
# Three simultaneous joins for four consecutive pentagons

In cyclic petal order 0,1,2,3,4,5,6 the first four are removed.
Join 6 to seam 1 through 0, and 4 to seam 3 through 3.
Join the hub to seam 2 through the two middle petals.
The resulting three regions all fit inside single stars.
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
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index 2 → V}
namespace Double

def lo : Fin 3 → Index 2 := ![6,1,3]
def hi : Fin 3 → Index 2 := ![0,2,4]
def pin : Fin 3 → Index 2 := ![1,2,3]
def centre : Fin 3 → Index 2 := ![0,1,3]

def patch (x : V) (P Y : Index 2 → V) (i : Fin 3) : Set V :=
  {v | (i = 1 ∧ v = x) ∨ v = P (lo i) ∨ v = P (hi i) ∨ v = Y (pin i)}

variable (b : Row G x P Y)
include b

theorem star (i : Fin 3) : Region.Patch G (P (centre i)) (patch x P Y i) := by
  have pair : hi i = lo i + 1 := by fin_cases i <;> rfl
  have cc : centre i = lo i ∨ centre i = hi i := by
    fin_cases i <;> decide +kernel
  have edge : G.Adj (P (lo i)) (P (hi i)) := by rw [pair]; exact b.next _
  have mem (v) (a : v ∈ patch x P Y i) : v ∈ core G (P (centre i)) := by
    rcases a with ⟨_,rfl⟩|rfl|rfl|rfl
    · exact .inr (b.spoke _).symm
    · rcases cc with f|f
      · exact .inl (congrArg P f.symm)
      rw [f]
      exact .inr edge.symm
    · rcases cc with f|f
      · rw [f]
        exact .inr edge
      exact .inl (congrArg P f.symm)
    exact .inr ((b.link _ _).mpr (by fin_cases i <;> decide +kernel))
  refine ⟨?_,fun v k s => False.elim (s (mem v k)),fun v k s => False.elim (s (mem v k))⟩
  rcases cc with f|f
  · exact .inr (.inl (congrArg P f))
  exact .inr (.inr (.inl (congrArg P f)))

theorem apart {i j : Fin 3} {v} (h : v ∈ patch x P Y i) (g : v ∈ patch x P Y j) : i = j := by
  have a : ∀ i j, lo i = lo j → i = j := by decide +kernel
  have c : ∀ i j, hi i = hi j → i = j := by decide +kernel
  have d : ∀ i j, pin i = pin j → i = j := by decide +kernel
  have e : ∀ i j, lo i ≠ hi j := by decide +kernel
  rcases h with ⟨f,rfl⟩|rfl|rfl|rfl
  · rcases g with ⟨l,_⟩|l|l|l
    · exact f.trans l.symm
    · exact False.elim ((b.spoke _).ne l)
    · exact False.elim ((b.spoke _).ne l)
    exact False.elim (b.seam l.symm)
  · rcases g with ⟨_,l⟩|l|l|l
    · exact False.elim ((b.spoke _).ne l.symm)
    · exact a i j (b.petals l)
    · exact False.elim (e i j (b.petals l))
    exact False.elim (b.away l.symm)
  · rcases g with ⟨_,l⟩|l|l|l
    · exact False.elim ((b.spoke _).ne l.symm)
    · exact False.elim (e j i (b.petals l.symm))
    · exact c i j (b.petals l)
    exact False.elim (b.away l.symm)
  rcases g with ⟨_,l⟩|l|l|l
  · exact False.elim (b.seam l)
  · exact False.elim (b.away l)
  · exact False.elim (b.away l)
  exact d i j (b.seams l)

theorem stock [Finite V] [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (smaller : Region.Supply G) :
    ∃ p, Region.Paints G (patch x P Y) p := by
  have r : Region.Regions G (patch x P Y) :=
    ⟨fun _ _ _ a d => apart b a d,fun i => (star b i).connected,
      fun i => (star b i).complement geo con⟩
  exact Region.family r geo con ⟨(x,P 1),b.spoke 1⟩ (i := 1)
    (.inl ⟨rfl,rfl⟩) (.inr (.inl rfl)) smaller

end Double
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
