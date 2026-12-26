import Mettapedia.Combinatorics.WitnessRigidity.PeelCertificate
import Mettapedia.Combinatorics.WitnessRigidity.Petersen

/-!
# A simultaneous certificate for the three smaller Petersen bounds

For every row there are four ports, one per incident column.
Each port stores the three other rows of that column. Entries
are little-endian digits in base 30. The soundness proof uses
the actual colourings of the two cycles.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable.Spokes
open Petersen Finset

def data : ℕ := 4778855734693848146667670227228455664592474515829606375442987622624799648931424369682062631713610988430034567079440644951838673119999347745141917680476836853397675146176891329734510902030150803352040586100787312146496316274725199380479322503247127514586402277540101444489645674508059965797310111341710048071936561118787158724546480470345497646920311066241940311595427757262928772801574382873296001045551934537549198778470540832481391170912575015198657585527439173787458396262237088564284728349400493446747804859123191765064332969745

def scheme : Scheme 30 where
  ports := 4
  width := 3
  rival i p j := digit 30 data (12*i+3*p+j)

theorem sound : scheme.Sound edge := by
  unfold Scheme.Sound
  decide +kernel

/-- After aligning an exposed edge with column zero, exactly one
of 17 and 26 is present and neither 27 nor 28 is present. -/
def Aligned (s : Finset Idx) :=
  27 ∉ s ∧ 28 ∉ s ∧ (26 ∈ s ↔ 17 ∉ s)

/-- Slots 0 through 25 are the free rows. Slot 26 selects the
one row at the aligned column. -/
def slot (i : ℕ) :=
  if i < 17 then i else if i = 17 then 26 else if i < 26 then i-1 else 25

def owner (j : ℕ) : Idx :=
  if j < 17 then ⟨j % 30, Nat.mod_lt _ (by decide)⟩
  else if j < 25 then ⟨(j+1) % 30, Nat.mod_lt _ (by decide)⟩
  else if j = 25 then 29 else 17

def input (h i : ℕ) :=
  if i < 22 then stripe i 22
  else if (stripe (i-22) 5).testBit h then ones 22 else 0

def pack (blank : ℕ) (g : ℕ → ℕ) (i : ℕ) :=
  if i = 27 ∨ i = 28 then 0
  else if i = 26 then blank ^^^ g 26
  else g (slot i)

def sample (h : ℕ) := pack (ones 22) (input h)

def targets := [(1,13), (2,19), (4,21)]

theorem slots : ∀ i : Idx, i ≠ 26 → i ≠ 27 → i ≠ 28 →
    slot i.val < 27 ∧ owner (slot i.val) = i := by decide +kernel

theorem pack_reads (s : Finset Idx) (align : Aligned s) (blank : ℕ)
    (g : ℕ → ℕ) (a : ℕ) (ha : blank.testBit a = true)
    (read : ∀ j < 27, (g j).testBit a = true ↔ owner j ∈ s) :
    Reads (pack blank g) a s := by
  intro i
  obtain ⟨hn, hm, pair⟩ := align
  by_cases e : i = 27
  · subst i; simp [pack, hn]
  by_cases b : i = 28
  · subst i; simp [pack, hm]
  by_cases c : i = 26
  · subst i
    have r : (g 26).testBit a = true ↔ 17 ∈ s := read 26 (by decide)
    change (blank ^^^ g 26).testBit a = true ↔ 26 ∈ s
    rw [Nat.testBit_xor, ha, pair, ← r]
    cases (g 26).testBit a <;> decide
  obtain ⟨size, eq⟩ := slots i c e b
  have n : ¬(i.val = 27 ∨ i.val = 28) := by
    rintro (v|v)
    · exact e (Fin.ext v)
    · exact b (Fin.ext v)
  have v : i.val ≠ 26 := fun h => c (Fin.ext h)
  simp only [pack, ite_eq_right n, ite_eq_right v]
  rw [read _ size, eq]

theorem covers (s : Finset Idx) (align : Aligned s) :
    ∃ h : Fin 32, ∃ a < 2^22, Reads (sample h.val) a s := by
  let f := fun j => decide (owner j ∈ s)
  obtain ⟨a, ha, low⟩ := complete 22 f
  obtain ⟨h, hh, high⟩ := complete 5 (fun j => f (j+22))
  have read (j : ℕ) (hj : j < 27) : (input h j).testBit a = true ↔ owner j ∈ s := by
    unfold input
    split
    · rename_i e; rw [low j e]; exact decide_eq_true_iff
    · rw [high _ (by omega), Nat.sub_add_cancel (by omega)]
      by_cases m : owner j ∈ s <;> simp [f, m, ones_bit ha]
  exact ⟨⟨h, hh⟩, a, ha, pack_reads s align _ _ a (ones_bit ha) read⟩

end Mettapedia.Combinatorics.WitnessRigidity.PeelTable.Spokes
