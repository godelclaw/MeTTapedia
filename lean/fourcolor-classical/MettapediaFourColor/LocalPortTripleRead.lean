import MettapediaFourColor.LocalPortTripleRows

/-!
# Reading the seven sites and the two exits

The four seams are distinct and outside the closed neighbourhood
of the hub. None of these facts requires a colouring hypothesis.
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

namespace Rows
variable (b : Rows R h J Y)
include b
local notation "r" => sites h J Y

theorem distinct : Function.Injective r := by
  have far (i j) : Y i ≠ J j := fun e => b.wheel.outer i (.inr (e.symm ▸ b.wheel.spoke j))
  have away (i j) : J j ≠ Y i := (far i j).symm
  have offH (i) : Y i ≠ h := fun e => b.wheel.outer i (.inl e)
  have fwd (i) : h ≠ Y i := (offH i).symm
  have sp (i) : h ≠ J i := (b.wheel.spoke i).ne
  have bk (i) : J i ≠ h := (sp i).symm
  have check (i j : Fin 7) : r i = r j → i = j := by
    fin_cases i <;> fin_cases j <;>
      simp [sites,far,away,offH,fwd,sp,bk,b.wheel.seams.eq_iff,b.wheel.petals.eq_iff]
  exact fun {i j} => check i j

theorem petalOff (i : Fin 7) (large : 3 ≤ i.val) :
    ¬Triangle.inside (J 2) (J 1) (J 0) (J i) := by
  rintro (e|e|e)
  all_goals have := b.wheel.petals e; subst i; contradiction

theorem far (i : Fin 7) : ¬Triangle.inside (J 2) (J 1) (J 0) (r i) := by
  have clear (l) : ¬Triangle.inside (J 2) (J 1) (J 0) (Y l) := by
    have d (k) : Y l ≠ J k := fun e => b.wheel.outer l (.inr (e.symm ▸ b.wheel.spoke k))
    exact fun e => e.elim (d _) (fun a => a.elim (d _) (d _))
  fin_cases i
  · have d (k) : h ≠ J k := (b.wheel.spoke k).ne
    exact fun e => e.elim (d 2) (fun a => a.elim (d 1) (d 0))
  exacts [b.petalOff 3 (by decide),clear 3,clear 2,clear 1,clear 0,b.petalOff 6 (by decide)]

theorem seven : Seven G (J 2) (J 1) (J 0) r (J 4) (J 5) where
  far := b.far
  ends := b.wheel.petals.ne (by decide)
  start i := by
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := (b.rims 2 (by decide)).covers e
      fin_cases j
      exacts [.inl rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr (.inl rfl))),
        .inr (.inr (.inr (.inr rfl)))]
    rintro (rfl|rfl|rfl|rfl|rfl)
    all_goals have e := (b.rims 2 (by decide)).spoke
    exacts [e 0,e 1,e 2,e 3,e 4]
  mid i := by
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := (b.rims 1 (by decide)).covers e
      fin_cases j
      exacts [.inr (.inl rfl),.inr (.inr (.inl rfl)),.inl rfl,
        .inr (.inr (.inr (.inl rfl))),.inr (.inr (.inr (.inr rfl)))]
    rintro (rfl|rfl|rfl|rfl|rfl)
    all_goals have e := (b.rims 1 (by decide)).spoke
    exacts [e 2,e 0,e 1,e 3,e 4]
  stop i := by
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := (b.rims 0 (by decide)).covers e
      fin_cases j
      exacts [.inr (.inr (.inr (.inr rfl))),.inr (.inl rfl),.inl rfl,.inr (.inr (.inl rfl)),
        .inr (.inr (.inr (.inl rfl)))]
    rintro (rfl|rfl|rfl|rfl|rfl)
    all_goals have e := (b.rims 0 (by decide)).spoke
    exacts [e 2,e 1,e 3,e 4,e 0]
  dist := b.distinct
  farV := b.petalOff 4 (by decide)
  farS := b.petalOff 5 (by decide)
  uv := b.wheel.next 3
  vs := b.wheel.next 4
  sz := b.wheel.next 5
  hub i := by
    change G.Adj h i ↔ i = J 2 ∨ i = J 1 ∨ i = J 0 ∨ i = J 3 ∨ i = J 4 ∨ i = J 5 ∨ i = J 6
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := b.cover e
      fin_cases j <;> simp
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact b.wheel.spoke _

end Rows
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
