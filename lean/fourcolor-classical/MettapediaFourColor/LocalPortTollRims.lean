import MettapediaFourColor.LocalPortToll

/-!
# Verifying one neighbourhood at a time
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open Fin.NatCast

def Tagged {n} (w : Rim n) := ∀ i, w i = 5 ∨ w i = 6 ∨ w i = 7

def options : (n : ℕ) → List (Rim n)
  | 0 => [Fin.elim0]
  | n+1 => [5,6,7].flatMap fun t =>
      (options n).map fun w => Fin.cons t w

theorem listed {n} (w : Rim n) (hw : Tagged w) : w ∈ options n := by
  induction n with
  | zero =>
    have e : w = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [options,e]
  | succ n ih =>
    simp only [options,List.mem_flatMap,List.mem_map]
    refine ⟨w 0,by simpa using hw 0,fun j => w j.succ,ih _ (fun j => hw _),?_⟩
    ext j
    cases j using Fin.cases <;> simp

variable {n : ℕ} [NeZero n]

def valid (n : ℕ) [NeZero n] := (options n).filter clear

theorem included {w : Rim n} (hw : Tagged w) (ok : clear w) : w ∈ valid n :=
  List.mem_filter.mpr ⟨listed w hw,ok⟩

def tip (d l r : ℕ) : ℤ :=
  let a := min l r
  let b := max l r
  if d = 5 then 0 else
  if d = 6 then
    if a = 5 then (if b = 5 then 0 else if b = 6 then 3 else 8)
    else if a = 6 ∧ b = 7 then 15 else 18
  else if a = 5 then (if b = 6 then 6 else 14) else 18

theorem tip_bound (d l r : ℕ) : 0 ≤ tip d l r ∧ tip d l r ≤ 21 := by
  unfold tip
  simp only
  split_ifs <;> omega

theorem tip_swap (d l r : ℕ) : tip d l r = tip d r l := by
  unfold tip
  rw [min_comm l r, max_comm l r]

def ceiling (d e l r : ℕ) : ℤ :=
  if d = 5 then tip e l r else if e = 5 then -tip d l r else
  if d = 7 ∧ e = 7 then 0 else 21

def allowance (v : View) := ceiling v.d v.e v.a v.x

def goodStar (n : ℕ) [NeZero n] :=
  (valid n).all fun w =>
    decide (84 * (6 - (n : ℤ)) ≤ total w + 14 * rent n (mouths w)) &&
    decide ((view w 0).bound ≤ allowance (view w 0))

set_option maxRecDepth 32768
set_option Elab.async false
theorem stars5 : goodStar 5 := by decide +kernel
theorem stars6 : goodStar 6 := by decide +kernel
theorem stars7 : goodStar 7 := by decide +kernel

theorem score {w : Rim n} (hw : Tagged w) (ok : clear w)
    (lo : 5 ≤ n) (hi : n ≤ 7) :
    84 * (6 - (n : ℤ)) ≤ total w + 14 * rent n (mouths w) ∧
      (view w 0).bound ≤ allowance (view w 0) := by
  have g : goodStar n := by
    rcases (show n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl|rfl|rfl
    exacts [stars5,stars6,stars7]
  have z := List.all_eq_true.mp g w (included hw ok)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using z

end FourColor.Augment.Local.Straight.Surround.Toll
