import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableRegisters

/-!
# The only optional read is a direct lookup of a data bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {p : ℕ} {B Z Y : Type}
variable {ι : Vec Z ↪ ZMod p} {e : B ↪ Vec Z} {u : Y → Table p (Vec Z)}

def last (e : B ↪ Vec Z) (ι : Vec Z ↪ ZMod p) (a : Addr p) : B ⊕ Bool :=
  if a.1 = 0 then
    match slot ι a.2 with
    | none => .inr false
    | some s =>
      match AddressMix.slot e s with
      | none => .inr false
      | some b => .inl b
  else if a.1 = 1 then .inr (decide (a.2 = 0)) else .inr (decide (a.1 = 2))

theorem final_output (e : B ↪ Vec Z) (ι : Vec Z ↪ ZMod p) (x : Bits (Site B Z Y))
    (a : Addr p) :
    Scan.answer ((double (source B Z Y)).bit x) (last e ι a) =
      value (put ι (padded e (x ∘ Sum.inl))) a := by
  by_cases hf : a.1 = 0
  · cases h : slot ι a.2 with
    | none => simp [last,value,hf,put,h,Scan.answer]
    | some j =>
      cases he : AddressMix.slot e j <;> simp [last,value,hf,put,h,AddressMix.padded,he,Scan.answer,bit_copy]
      rfl
  simp only [last,hf,ite_false,value]
  split <;> rfl

def scan (e : B ↪ Vec Z) (ι : Vec Z ↪ ZMod p) (u : Y → Table p (Vec Z)) :
    Scan (Site B Z Y) B (Reg p (Vec Z)) where
  start := 0
  step := accumulate (weights e) u
  last r := last e ι r.2

variable [Fintype B] [Fintype Z] [Fintype Y]

theorem finished (e : B ↪ Vec Z) (ι : Vec Z ↪ ZMod p) (u : Y → Table p (Vec Z))
    (x : Bits (Site B Z Y)) :
    (scan e ι u).finish (line B Z Y) ((double (source B Z Y)).bit x) (scan e ι u).start =
      let r := store (sumBits (weights e) univ (x ∘ Sum.inl)) (sumBits u univ (x ∘ Sum.inr))
      last e ι r.2 := by
  simp only [Scan.finish,scan,bit_original]
  have hh := register (weights e) u x
  unfold atBit at hh
  rw [line,hh]

theorem computes (e : B ↪ Vec Z) (ι : Vec Z ↪ ZMod p) (u : Y → Table p (Vec Z)) :
    ResidualMemory.project (double (source B Z Y))
      (Wins ((scan e ι u).program (line B Z Y))) = test (encode e) ι u := by
  funext x
  apply propext
  rw [ResidualMemory.project,Scan.wins,finished,final_output]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
