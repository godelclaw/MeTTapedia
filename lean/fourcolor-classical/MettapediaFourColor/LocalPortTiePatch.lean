import MettapediaFourColor.LocalPortTieRing

/-!
# Two simultaneous contractions supply the tie

The main region contains alternate seams through index n.
The other joins seam n + 2 to the middle retained petal through
the hinge. Only the hinge requires a fresh colour on reopening.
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

def mainPart (x : V) (P Y : Index n → V) : Set V :=
  {v | cut x P v ∨ ∃ i : Index n, i.val ≤ n ∧ i.val % 2 = 0 ∧ v = Y i}

def tiePart (P Y : Index n → V) : Set V :=
  {v | v = P (hinge n) ∨ v = P (tip n) ∨ v = Y (hinge n)}

namespace Row
variable (b : Row G x P Y)
include b

theorem seam {i : Index n} : Y i ≠ x := fun e => b.outer i (.inl e)
theorem away {i j : Index n} : Y i ≠ P j :=
  fun e => b.outer i (.inr (e.symm ▸ b.spoke j))

theorem late {i : Index n} (t : n + 2 ≤ i.val) : P i ∉ mainPart x P Y := by
  rintro (e|⟨j,_,_,e⟩)
  · exact b.spokeOff t e
  exact b.away e.symm

theorem kept {i : Index n} (t : n < i.val) : Y i ∉ mainPart x P Y := by
  rintro (e|⟨j,l,_,e⟩)
  · exact b.seamOff i e
  have := congrArg Fin.val (b.seams e)
  omega

theorem upper : Region.Patch G x (mainPart x P Y) := by
  have sub (v) (a : v ∈ mainPart x P Y) : v ∈ body x P Y := by
    rcases a with (e|⟨i,l,e⟩)|⟨i,l,o,e⟩
    · exact .inl e
    · exact .inr (.inl ⟨i,by omega,e⟩)
    exact .inr (.inr ⟨i,⟨by omega,o⟩,e⟩)
  refine ⟨.inl (.inl rfl),?_,fun v a f w c g =>
    (body_patch b.toFrame).spaced _ (sub v a) f _ (sub w c) g⟩
  rintro v ((e|⟨i,_,e⟩)|⟨i,h,_,e⟩) off
  · exact False.elim (off (.inl e))
  · exact False.elim (off (.inr (e.symm ▸ b.spoke i)))
  exact ⟨P i,.inl (.inr ⟨i,by omega,rfl⟩),b.spoke i,e.symm ▸ (b.link i i).mpr (.inr rfl)⟩

theorem lower : Region.Patch G (P (hinge n)) (tiePart P Y) := by
  have mem (v) (a : v ∈ tiePart P Y) : v ∈ core G (P (hinge n)) := by
    rcases a with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (by rw [← turnTip]; exact b.next _)
    exact .inr ((b.link _ _).mpr (.inr rfl))
  exact ⟨.inl rfl,fun _ a off => False.elim (off (mem _ a)),
    fun _ a off => False.elim (off (mem _ a))⟩

theorem apart : Disjoint (mainPart x P Y) (tiePart P Y) := by
  apply Set.disjoint_left.mpr
  rintro _ a (rfl|rfl|rfl)
  · exact b.late le_rfl a
  · exact b.late (by simp [tip]) a
  exact b.kept (by simp [hinge]) a

theorem joint [Finite V] [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (smaller : Region.Supply G) :
    ∃ p, Region.Joint G (mainPart x P Y) (tiePart P Y) p :=
  Region.pair geo con b.upper b.lower b.apart ⟨(x,P 0),b.spoke 0⟩
    (.inl (.inl rfl)) (.inl (.inr ⟨0,by simp,rfl⟩)) smaller

theorem short {i j : Index n} (a : i.val < n + 3) (e : G.Adj (P i) (P j)) (s : ¬cut x P (P j)) :
    i + 1 = j ∨ i = 0 ∧ j = root n := by
  rcases b.chord e with p|p
  · exact .inl p.symm
  right
  by_cases k : j.val < n + 4
  · have l := advance _ k
    rw [← p] at l
    exact False.elim (s (.inr ⟨j,by omega,rfl⟩))
  have eq : j = root n := Fin.ext (by dsimp [root]; omega)
  exact ⟨by rw [p,eq,wrap],eq⟩

theorem contacts {i : Index n} (a : i.val < n + 3) (skin : Thin G x P Y i)
    {v} (e : G.Adj (P i) v) (off : ¬cut x P v) :
    v = Y i ∨ v = Y (i + 1) ∨ v = P (i + 1) ∨ i = 0 ∧ v = P (root n) := by
  by_cases h : v ∈ core G x
  · rcases h with f|l
    · exact False.elim (off (.inl f))
    obtain ⟨j,rfl⟩ := b.cover l
    rcases b.short a e off with k|⟨m,k⟩
    · exact .inr (.inr (.inl (congrArg _ k.symm)))
    exact .inr (.inr (.inr ⟨m,congrArg _ k⟩))
  exact (skin v h e).imp_right Or.inl

end Row
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
