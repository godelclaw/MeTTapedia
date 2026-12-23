import MettapediaFourColor.LocalPortAlternation

/-!
# Moving a defect around a short rim

Use the first position as the target on a pentagon. On a hexagon
choose two distinct targets. Stop if a colour is absent or a target
colour occurs only once. Otherwise partition the palette into pairs.
A component meeting some but not all occurrences of its pair can be
switched. Its footprint is constant on each run of that pair.

The rank of a hexagon depends only on the distances between repeats.
A triple occupies alternate sites. Two doubles give zero, one or two
opposite pairs. With one opposite pair, distinguish whether the two
targets carry the other repeated colour. The short check below
allows every footprint consistent with the runs.
-/
namespace FourColor.Augment.Local.Port.RimWord
open Mettapedia.GraphTheory.FourColor
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n : ℕ} [NeZero n]

abbrev Word (n : ℕ) := Fin n → Ink

abbrev Stop (w : Word n) (j : Fin n) :=
  (∃ c : Ink, ∀ i, c ≠ w i) ∨ (∀ i, w i = w 0 → i = 0) ∨ (∀ i, w i = w j → i = j)

def score (w : Word n) (j : Fin n) : ℕ :=
  if Stop w j then 0 else
  if n = 5 then 1 else
  if (w 0 = w 2 ∧ w 2 = w 4) ∨ (w 1 = w 3 ∧ w 3 = w 5) then 2 else
  let k := (if w 0 = w 3 then 1 else 0) + (if w 1 = w 4 then 1 else 0) +
    (if w 2 = w 5 then 1 else 0)
  if k = 1 then (if w 0 = w j ∧ j ≠ 3 then 3 else 1)
  else if k = 0 then 5 else 4

abbrev Proper (w : Word n) := ∀ i, w i ≠ w (i+1)

abbrev Pattern (w : Word n) (a : Ink) (b : Fin n → Bool) :=
  (∀ i, bit a (w i) = bit a (w (i+1)) → b i = b (i+1)) ∧
  (∃ t : F2, (∀ i, b i = true → bit a (w i) = t) ∧
    (∃ i, b i = true) ∧ (∃ i, b i = false ∧ bit a (w i) = t))

abbrev Child (w : Word n) (a : Ink) (b : Fin n → Bool) : Word n :=
  fun i => if b i then w i + a else w i

abbrev Many (w : Word n) (a : Ink) :=
  3 ≤ (Finset.univ.filter fun i => bit a (w i) ≠ bit a (w (i+1))).card

abbrev Falls (w : Word n) (j : Fin n) (a : Ink) (b : Fin n → Bool) :=
  Pattern w a b → score (Child w a b) j < score w j

def Choice (w : Word n) (j : Fin n) :=
  ∃ a : Ink, a ≠ 0 ∧ Many w a ∧ ∀ b, Falls w j a b

set_option maxHeartbeats 1600000 in
-- Allow kernel reduction of both the proper rim words and their switch footprints.
private theorem five :
    ∀ x y z : Ink, let w : Word 5 := ![0,(0,1),x,y,z]
    Proper w → ¬ Stop w 0 →
    ∃ a : Ink, a ≠ 0 ∧ Many w a ∧ ∀ l m r s t : Bool, Falls w 0 a ![l,m,r,s,t] := by
  decide +kernel

set_option maxHeartbeats 3200000 in
-- Allow kernel reduction of both the proper rim words and their switch footprints.
private theorem six :
    ∀ x y z v : Ink, let w : Word 6 := ![0,(0,1),x,y,z,v]
    Proper w → ∀ j, j ≠ 0 → ¬ Stop w j →
    ∃ a : Ink, a ≠ 0 ∧ Many w a ∧ ∀ k l m r s t : Bool, Falls w j a ![k,l,m,r,s,t] := by
  decide +kernel

theorem choose {w : Word n} {j : Fin n} (size : n = 5 ∧ j = 0 ∨ n = 6 ∧ j ≠ 0)
    (first : w 0 = 0) (second : w 1 = (0, 1)) (good : Proper w) (keep : ¬ Stop w j) :
    Choice w j := by
  rcases size with ⟨rfl,rfl⟩|⟨rfl,d⟩
  · have eq : ![0,(0,1),w 2,w 3,w 4] = w := by
      funext i
      fin_cases i
      · exact first.symm
      · exact second.symm
      all_goals rfl
    have lem := five (w 2) (w 3) (w 4)
    dsimp only at lem
    rw [eq] at lem
    obtain ⟨a,nz,c,r⟩ := lem good keep
    refine ⟨a,nz,c,fun b => ?_⟩
    have e : ![b 0,b 1,b 2,b 3,b 4] = b := by funext i; fin_cases i <;> rfl
    exact e ▸ r (b 0) (b 1) (b 2) (b 3) (b 4)
  have eq : ![0,(0,1),w 2,w 3,w 4,w 5] = w := by
    funext i
    fin_cases i
    · exact first.symm
    · exact second.symm
    all_goals rfl
  have lem := six (w 2) (w 3) (w 4) (w 5)
  dsimp only at lem
  rw [eq] at lem
  obtain ⟨a,nz,c,r⟩ := lem good j d keep
  refine ⟨a,nz,c,fun b => ?_⟩
  have e : ![b 0,b 1,b 2,b 3,b 4,b 5] = b := by funext i; fin_cases i <;> rfl
  exact e ▸ r (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)

theorem score_equiv (e : Equiv.Perm Ink) (w : Word n) (j : Fin n) :
    score (e ∘ w) j = score w j := by
  have z : Stop (e ∘ w) j ↔ Stop w j := by
    unfold Stop
    rw [e.surjective.exists]
    simp only [Function.comp_apply,ne_eq,e.injective.eq_iff]
  simp only [score,z,Function.comp_apply,e.injective.eq_iff]
end FourColor.Augment.Local.Port.RimWord
