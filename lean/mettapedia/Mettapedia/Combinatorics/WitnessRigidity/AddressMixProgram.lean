import Mettapedia.Combinatorics.WitnessRigidity.AddressMixData
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryProject
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixRegisters

/-!
# Only a data output uses a second copy, after the complete scan
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {B Z Y : Type} {e : B ↪ Vec Z} {u : Y → Batch (Vec Z)}

abbrev Site (B Z Y : Type) := (B ⊕ Z) ⊕ Y

def source (B Z Y : Type) : B ↪ Site B Z Y where
  toFun b := .inl (.inl b)
  inj' _ _ h := Sum.inl.inj (Sum.inl.inj h)

def last (e : B ↪ Vec Z) (p : 𝔽) (a : Addr (Vec Z)) : B ⊕ Bool :=
  if p = 0 then
    if a.1 = 0 then
      if a.2.1 = 0 then
        match slot e a.2.2 with
        | none => .inr false
        | some b => .inl b
      else .inr (decide (a.2.2 = 0))
    else .inr (decide (a.2.1 ≠ 0))
  else .inr false

theorem final_output (e : B ↪ Vec Z) (x : Bits (Site B Z Y)) (p : 𝔽) (a : Addr (Vec Z)) :
    Scan.answer ((double (source B Z Y)).bit x) (last e p a) = true ↔
      p = 0 ∧ value (padded e (x ∘ Sum.inl)) a = true := by
  by_cases hp : p = 0
  · by_cases hf : a.1 = 0
    · by_cases hs : a.2.1 = 0
      · cases he : slot e a.2.2 <;>
          simp [last,value,hp,hf,hs,padded,he,Scan.answer,bit_copy]
        rfl
      simp [last,value,hp,hf,hs,Scan.answer]
    simp [last,value,hp,hf,Scan.answer]
  simp [last,hp,Scan.answer]

def scan (e : B ↪ Vec Z) (u : Y → Batch (Vec Z)) : Scan (Site B Z Y) B (Reg (Vec Z)) where
  start := 0
  step := accumulate (weights e) u
  last r := last e r.1.1 r.2

variable [Fintype B] [Fintype Z] [Fintype Y]

abbrev line (B Z Y : Type) [Fintype B] [Fintype Z] [Fintype Y] :=
  order (B ⊕ Z) Y

theorem finished (e : B ↪ Vec Z) (u : Y → Batch (Vec Z)) (x : Bits (Site B Z Y)) :
    (scan e u).finish (line B Z Y) ((double (source B Z Y)).bit x) (scan e u).start =
      let r := store (sumBits (withParity (weights e)) univ (x ∘ Sum.inl))
        (sumBits (withParity u) univ (x ∘ Sum.inr))
      last e r.1.1 r.2 := by
  simp only [Scan.finish,scan,bit_original]
  have hh := register (weights e) u x
  unfold atBit at hh
  rw [line,hh]

theorem computes (e : B ↪ Vec Z) (u : Y → Batch (Vec Z)) :
    ResidualMemory.project (double (source B Z Y)) (Wins ((scan e u).program (line B Z Y))) =
      test (encode e) u := by
  funext x
  apply propext
  rw [ResidualMemory.project,Scan.wins,finished,final_output]
  simp only [test,good,config,store,Code.key,encode,payload]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
