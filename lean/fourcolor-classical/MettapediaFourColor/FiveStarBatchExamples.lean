import MettapediaFourColor.HoleBatchTransport
import MettapediaFourColor.HoleComponentSurgeryExample
import MettapediaFourColor.PartialWheelSourceObstruction

/-!
# Batch transport at an actual strip cap and fan petal

The two existing spherical triangulations supply complete facial five-stars.
Every compatible old field and arbitrary target batch has a physical source
batch, the same valid hole exchange, and at most one correction switch.
The native geometry is independent of the colouring. This is transport,
not a claim that either whole family always finishes.
-/

namespace FourColor.FiveStarBatchExamples

open Color SimpleGraph FacialHoleExchange HoleBatchTransport
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

def stripPort (i : Fin 5) : {v : Fin 15 // v ≠ 13} :=
  ⟨(![10,3,4,5,12] : Fin 5 → Fin 15) i,by fin_cases i <;> decide +kernel⟩

def stripStar : Star FacialHoleExamples.straightRotation 5 where
  centre := 13
  port := stripPort
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

def fanPort (i : Fin 5) : {v : Fin 16 // v ≠ 9} :=
  ⟨(![10,8,2,3,4] : Fin 5 → Fin 16) i,by fin_cases i <;> decide +kernel⟩

def fanStar : Star PartialWheelSourceObstruction.targetRotation 5 where
  centre := 9
  port := fanPort
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

/-- The cap in the existing fifteen-vertex strip sphere. -/
theorem strip_transport
    (C : (FacialHoleExchange.Deleted FacialHoleExamples.straight 10).Coloring Color)
    (unique : ∀ x : {v : Fin 15 // v ≠ 10}, FacialHoleExamples.straight.Adj 10 x →
      C x = C ⟨13,by decide⟩ → x = ⟨13,by decide⟩)
    (b : Color) (T : Batch (moved C ⟨13,by decide⟩ unique) (C ⟨13,by decide⟩) b) :
    Nonempty (History C (sourceBatch C ⟨13,by decide⟩ unique b T).switch) ∧
      ∃ h : History (prepared C ⟨13,by decide⟩ unique b T) T.switch, h.length ≤ 1 :=
  ⟨Batch.physical _,five_transport_history C _ unique stripStar
    FacialHoleExamples.straight_triangular rfl rfl b T⟩

/-- A degree-five petal of the existing hub-seven fan sphere. -/
theorem fan_transport
    (C : (FacialHoleExchange.Deleted PartialWheelSourceObstruction.target 10).Coloring Color)
    (unique : ∀ x : {v : Fin 16 // v ≠ 10}, PartialWheelSourceObstruction.target.Adj 10 x →
      C x = C ⟨9,by decide⟩ → x = ⟨9,by decide⟩)
    (b : Color) (T : Batch (moved C ⟨9,by decide⟩ unique) (C ⟨9,by decide⟩) b) :
    Nonempty (History C (sourceBatch C ⟨9,by decide⟩ unique b T).switch) ∧
      ∃ h : History (prepared C ⟨9,by decide⟩ unique b T) T.switch, h.length ≤ 1 :=
  ⟨Batch.physical _,five_transport_history C _ unique fanStar
    PartialWheelSourceObstruction.target_triangular rfl rfl b T⟩

def stripInput : (FacialHoleExchange.Deleted FacialHoleExamples.straight 10).Coloring Color :=
  .mk (fun v => HoleComponentSurgeryExample.newValues 0 v) (fun {u v} edge =>
    (by decide +kernel : ∀ u v : Fin 15, u ≠ 10 → v ≠ 10 →
      FacialHoleExamples.straight.Adj u v →
      HoleComponentSurgeryExample.newValues 0 u ≠
        HoleComponentSurgeryExample.newValues 0 v) u v u.property v.property edge)

private theorem stripUnique : ∀ x : {v : Fin 15 // v ≠ 10},
    FacialHoleExamples.straight.Adj 10 x → stripInput x = stripInput ⟨13,by decide⟩ →
      x = ⟨13,by decide⟩ := by
  intro x edge same
  exact Subtype.ext ((by decide +kernel : ∀ v : Fin 15, v ≠ 10 →
    FacialHoleExamples.straight.Adj 10 v →
    HoleComponentSurgeryExample.newValues 0 v = HoleComponentSurgeryExample.newValues 0 13 →
    v = 13) x.val x.property edge same)

private theorem stripMoved_eval (v : {v : Fin 15 // v ≠ 13}) :
    moved stripInput ⟨13,by decide⟩ stripUnique v =
      if v.val = 10 then c0 else HoleComponentSurgeryExample.newValues 0 v := by
  change (if h : v.val = 10 then _ else _) = _
  split_ifs <;> rfl

private theorem stripPair_isolated : ∀ u v : Fin 15, u ≠ 13 → v ≠ 13 →
    FacialHoleExamples.straight.Adj u v →
    ((if u = 10 then c0 else HoleComponentSurgeryExample.newValues 0 u) = c0 ∨
      (if u = 10 then c0 else HoleComponentSurgeryExample.newValues 0 u) = c1) →
    ((if v = 10 then c0 else HoleComponentSurgeryExample.newValues 0 v) = c0 ∨
      (if v = 10 then c0 else HoleComponentSurgeryExample.newValues 0 v) = c1) →
    u ≠ 4 ∧ v ≠ 4 := by decide +kernel

def stripBatch : Batch (moved stripInput ⟨13,by decide⟩ stripUnique)
    (stripInput ⟨13,by decide⟩) c1 where
  support := {v | v.val = 4}
  active := by
    intro x mem
    right
    rw [stripMoved_eval,show x.val = 4 from mem]
    decide +kernel
  closed := by
    intro x y edge ax ay
    change _ = c0 ∨ _ = c1 at ax ay
    rw [stripMoved_eval] at ax ay
    have outside := stripPair_isolated x.val y.val x.property y.property edge ax ay
    exact iff_of_false outside.1 outside.2

/-- The correction in this saved physical field is genuinely nonempty. -/
theorem strip_nonempty_correction :
    (⟨4,by decide⟩ : {v : Fin 15 // v ≠ 13}) ∈
      (correctionBatch stripInput ⟨13,by decide⟩ stripUnique c1 stripBatch).support := by
  have inside : (⟨4,by decide⟩ : {v : Fin 15 // v ≠ 10}) ∈
      cluster stripInput ⟨13,by decide⟩ c1 :=
    stripInput.mem_kempeComponentSet_of_adj
      (next_mem_cluster stripInput ⟨13,by decide⟩ c1) (by decide +kernel) (Or.inr rfl)
  exact ⟨by decide,inside,by change (4 : Fin 15) = 4 ↔ (10 : Fin 15) ≠ 4; decide⟩

theorem strip_requires_correction :
    prepared stripInput ⟨13,by decide⟩ stripUnique c1 stripBatch ≠ stripBatch.switch := by
  intro same
  let x : {v : Fin 15 // v ≠ 13} := ⟨4,by decide⟩
  have changed := (Equiv.swap_apply_ne_self_iff).mpr
    ⟨(by decide : stripInput ⟨13,by decide⟩ ≠ c1),
      correction_active stripInput ⟨13,by decide⟩ stripUnique c1 stripBatch x
        strip_nonempty_correction⟩
  have identity := correction_switch_pointwise stripInput ⟨13,by decide⟩
    stripUnique c1 stripBatch x
  have hit : x ∈ correctionSupport stripInput ⟨13,by decide⟩ stripUnique c1 stripBatch :=
    strip_nonempty_correction
  rw [ite_eq_left hit] at identity
  exact changed (identity.symm.trans (congrArg (fun field => field x) same).symm)

theorem strip_physical_witness :
    Nonempty (History stripInput
      (sourceBatch stripInput ⟨13,by decide⟩ stripUnique c1 stripBatch).switch) ∧
      ∃ h : History (prepared stripInput ⟨13,by decide⟩ stripUnique c1 stripBatch)
        stripBatch.switch, h.length ≤ 1 :=
  strip_transport stripInput stripUnique c1 stripBatch

end FourColor.FiveStarBatchExamples
