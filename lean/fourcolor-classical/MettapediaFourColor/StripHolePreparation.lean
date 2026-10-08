import MettapediaFourColor.FiveHolePreparation
import MettapediaFourColor.StripHoleSurgeryExample

/-!
# Every smaller-map colouring supplies geometric strip preparation

The actual degree-five star is read from the literal hole surgery. All
induction colourings enter the uniform preparation theorem through its two
added graph edges. Every endpoint supplies one jointly compatible witness
for all seven retained source vertices. No chosen boundary word, selected
core colours or component guard is a premise.

The prepared-end branch remains a repair obligation. It does not establish
a successful family reduction or independently supplied occurrence.
-/

namespace FourColor.StripHolePreparation

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripPartialColouring
open StripHoleSurgeryExample
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 10000

def neighbours : Fin 5 → Fin 39 := ![0,1,36,37,10]
theorem neighbours_away : ∀ i, neighbours i ≠ 38 := by decide +kernel

def star : FiveHolePreparation.Star ambientRotation where
  centre := 38
  port i := ⟨neighbours i,neighbours_away i⟩
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

def retained (v : Fin 38) : {v : Fin 39 // v ≠ star.centre} :=
  ⟨v.castSucc,by intro same; have := congrArg Fin.val same; simp [star] at this; omega⟩

def fromDeleted : star.Deleted →g smaller where
  toFun v := ⟨v.val.val,by
    have ne : v.val.val ≠ 38 := fun equal => v.property (Fin.ext equal)
    have bound := v.val.isLt
    omega⟩
  map_rel' := by
    intro u v edge
    have un : u.val.val ≠ 38 := fun equal => u.property (Fin.ext equal)
    have vn : v.val.val ≠ 38 := fun equal => v.property (Fin.ext equal)
    have ub := u.val.isLt
    have vb := v.val.isLt
    have hu : (⟨u.val.val,by omega⟩ : Fin 38).castSucc = u.val := Fin.ext rfl
    have hv : (⟨v.val.val,by omega⟩ : Fin 38).castSucc = v.val := Fin.ext rfl
    apply partial_le
    change ambient.Adj _ _
    simpa only [hu,hv] using (show ambient.Adj u.val v.val from edge)

theorem added_fan_edges :
    smaller.Adj (fromDeleted (star.port 0)) (fromDeleted (star.port 2)) ∧
      smaller.Adj (fromDeleted (star.port 0)) (fromDeleted (star.port 3)) := by
  decide +kernel

def sourceHom : StripTriangleInput.Source →g star.Deleted where
  toFun v := retained (retainedVertex v)
  map_rel' := by
    intro u v edge
    change ambient.Adj (retainedVertex u).castSucc (retainedVertex v).castSucc
    have left : (retainedVertex u).castSucc = sourceVertex u.val := Fin.ext rfl
    have right : (retainedVertex v).castSucc = sourceVertex v.val := Fin.ext rfl
    rw [left,right]
    exact source_edges u.val v.val edge

/-- All induction colourings enter, and the endpoint retains the exact
joint source witness from that same physical colouring. -/
theorem supplied_preparation (C : smaller.Coloring Color) :
    ∃ D : star.Deleted.Coloring Color, ∃ h : History (C.comp fromDeleted) D,
      h.length ≤ 2 ∧ (star.Closes D ∨ star.Prepared D) ∧
      ∃ f, ValidExcept (StripTriangleInput.boundary star.Deleted sourceHom D) {7} f := by
  obtain ⟨D,h,length,result⟩ := star.induction_input ambientTriangular ambientCyclic
    ambientConnected ambientPlanar smaller fromDeleted added_fan_edges.1 added_fan_edges.2 C
  exact ⟨D,h,length,result,StripTriangleInput.supplied star.Deleted sourceHom D⟩

end FourColor.StripHolePreparation
