import MettapediaFourColor.LocalPortFloodFree

/-!
# A pentagon without a free corner needs two other pentagons within two steps
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R)

def AtTwo (H : SimpleGraph W) [H.LocallyFinite] (p y : W) :=
  H.degree y = 5 ∧ ¬H.Adj p y ∧ y ≠ p ∧ ∃ x, H.Adj p x ∧ H.Adj x y

def Crowded (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∃ y z, AtTwo H p y ∧ AtTwo H p z ∧ y ≠ z

variable {p : W} (iso : Isolated H p) (locked : ¬FreeCorner H p)

omit [Finite W] in
theorem blocked_pair {x y : W} (a : H.Adj p x) (b : H.Adj p y)
    (e : H.Adj x y) (no : ¬FreeCorner H p) :
    ∃ z, (z = x ∨ z = y) ∧ H.Adj p z ∧ ¬Plain H p z := by
  by_cases f : Plain H p x
  · exact ⟨y,.inr rfl,b,fun t => no ⟨_,_,a,b,e,f,t⟩⟩
  exact ⟨x,.inl rfl,a,f⟩

omit [Finite W] in
theorem blocked_witness {x : W} (i : Isolated H p) (a : H.Adj p x) (b : ¬Plain H p x) :
    ∃ y, AtTwo H p y ∧ H.Adj x y := by
  unfold Plain at b
  push Not at b
  obtain ⟨y,f,n,e⟩ := b
  exact ⟨y,⟨e,fun c => by have := i.2 y c; omega,n,x,a,f⟩,f⟩

include geo iso locked in
theorem crowded : Crowded H p := by
  have step {i j : Index 0} (d : H.Dart) (start : d.fst = p)
      (e : j = i + 1 ∨ i = j + 1) :
      ∃ z, (z = petal R d i ∨ z = petal R d j) ∧ H.Adj p z ∧ ¬Plain H p z := by
    have d5 : H.degree d.fst = 5 := start.symm ▸ iso.1
    exact blocked_pair (start ▸ petal_adjacent R d i) (start ▸ petal_adjacent R d j)
      ((petal_edge_iff R d geo.cyclic d5 geo.triangular geo.triangle_facial _ _).mpr e) locked
  obtain ⟨t,a⟩ := (degree_pos_iff_exists_adj (G := H) (v := p)).mp (by rw [iso.1]; decide)
  obtain ⟨x,_,u,c⟩ := step (i := 0) (j := 1) ⟨(p,t),a⟩ rfl (by decide)
  obtain ⟨y,s,f⟩ := blocked_witness iso u c
  let d : H.Dart := ⟨(p,x),u⟩
  obtain ⟨w,h,v,l⟩ := step (i := 2) (j := 3) d rfl (by decide)
  obtain ⟨z,r,b⟩ := blocked_witness iso v l
  have diff : w ≠ x ∧ ¬H.Adj x w := by
    have dd (i : Index 0) (ne : i ≠ 0) (away : ¬(i = 0 + 1 ∨ 0 = i + 1)) :
        petal R d i ≠ x ∧ ¬H.Adj x (petal R d i) :=
      ⟨fun eq => ne (petal_injective R d geo.cyclic (n := 0) iso.1 eq),
        fun adj => away ((petal_edge_iff R d geo.cyclic (n := 0) iso.1
          geo.triangular geo.triangle_facial 0 i).mp adj)⟩
    rcases h with rfl|rfl <;> exact dd _ (by decide) (by decide)
  refine ⟨y,z,s,r,?_⟩
  rintro rfl
  exact ((square geo) u f b.symm v.symm s.2.2.1.symm diff.1.symm).elim s.2.1 diff.2

end Flood

end
end FourColor.Augment.Local.Port.Height
