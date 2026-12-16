import Mettapedia.Combinatorics.WitnessRigidity.CentralLayer
import Mettapedia.Combinatorics.WitnessRigidity.Elementary

/-!
# All affine bit reads of a layer complement

There is only one possible source of additional bits after pins,
copies and inversions. In characteristic three the sign of the
normalized nonzero residue provides one extra Boolean label.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

variable {L : Layer ι}

inductive Column (ι : Type*) where
  | pin
  | input (i : ι)
  | residue

/-- A column may be read directly or inverted. -/
structure Output (ι : Type*) where
  column : Column ι
  inverted : Bool

def Column.valid (K : Type*) [Field K] (S : Finset ι) : Column ι → Prop
  | .pin => True
  | .input j => j ∈ S
  | .residue => (3:K) = 0

def Column.value (L : Layer ι) (K : Type*) [Field K] (z : Finset ι) : Column ι → K
  | .pin => 0
  | .input j => bit K j z
  | .residue => L.score K z - 1

def Output.value (w : Output ι) (L : Layer ι) (K : Type*) [Field K] (z : Finset ι) : K :=
  if w.inverted then 1 - w.column.value L K z else w.column.value L K z

theorem Output.linear (w : Output ι) (L : Layer ι) (K : Type*) [Field K] :
    LinearForm (w.value L K) := by
  have hc : LinearForm (fun z => w.column.value L K z) := by
    cases w.column with
    | pin => exact LinearForm.const 0
    | input j => exact LinearForm.bit K j
    | residue => exact (L.linear K).sub (LinearForm.const 1)
  unfold value
  split
  · exact (LinearForm.const 1).sub hc
  · exact hc

omit [DecidableEq K] in
theorem Output.bit {w : Output ι} (hw : Column.valid K S w.column)
    (hz : L.score K z ≠ 0) : w.value L K z = 0 ∨ w.value L K z = 1 := by
  have hv : w.column.value L K z = 0 ∨ w.column.value L K z = 1 := by
    revert hw
    cases w.column with
    | pin => intro; exact .inl rfl
    | input j => intro; exact bit_eq_zero_or_one K j z
    | residue =>
      intro hp
      change (3:K) = 0 at hp
      change L.score K z - 1 = 0 ∨ L.score K z - 1 = 1
      rcases (L.ternary hp z).resolve_left hz with e|e
      · exact .inl (sub_eq_zero.mpr e)
      · exact .inr (by linear_combination e - hp)
  unfold value
  split
  · rcases hv with a|a <;> simp [a]
  · exact hv

omit [DecidableEq K] in
theorem Elementary.column (hh : Elementary S h) (L : Layer ι) :
    ∃ w : Output ι, w.column.valid K S ∧ ∀ z ⊆ S, h z = w.value L K z := by
  rcases hh with e|e|⟨i,hi,e|e⟩
  · exact ⟨⟨.pin,false⟩,True.intro,e⟩
  · exact ⟨⟨.pin,true⟩,True.intro,fun z hz => by
      simpa [Output.value,Column.value] using e _ hz⟩
  · exact ⟨⟨.input i,false⟩,hi,e⟩
  · exact ⟨⟨.input i,true⟩,hi,e⟩

/-- One oriented layer classifies every affine bit on the same domain.
Even the extensions off the domain agree throughout the selected cube. -/
theorem Band.column_iff (b : Band S g) (hi : i ∈ S) (ci : slope g i ≠ 0)
    (he : ∀ z ⊆ S, g z = slope g i * L.score K z) (hh : LinearForm h) :
    BitOn S g h ↔ ∃ w : Output ι, w.column.valid K S ∧ ∀ z ⊆ S, h z = w.value L K z := by
  constructor
  · intro r
    by_cases small : (directions S h).card ≤ 1
    · exact (hh.elementary (r.enough b.lo) small).column L
    obtain ⟨hp,e|e⟩ := r.exceptional b (not_le.mp small) hi ci
    · refine ⟨⟨.residue,false⟩,hp,fun z hz => ?_⟩
      change h z = L.score K z - 1
      rw [e z hz,he z hz,mul_div_cancel_left₀ _ ci]
    · refine ⟨⟨.residue,true⟩,hp,fun z hz => ?_⟩
      change h z = 1 - (L.score K z - 1)
      rw [e z hz,he z hz,neg_div,mul_div_cancel_left₀ _ ci]
      linear_combination -hp
  · rintro ⟨w,hw,eq⟩
    refine ⟨hh,fun z hz hn => ?_⟩
    rw [eq z hz]
    exact Output.bit hw (fun e => hn (by rw [he z hz,e,mul_zero]))

end Mettapedia.Combinatorics.WitnessRigidity
