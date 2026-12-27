import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawSignature

/-!
# Charging separately for a change of public input and a failure inside a public class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

def outside (u : X → C) (v : Y → C) (z : X × Y) := u z.1 ≠ v z.2
def inside (u : X → C) (v : Y → C) (e : X × Y → Prop) (z : X × Y) :=
  u z.1 = v z.2 ∧ e z
def either (u : X → C) (v : Y → C) (e : X × Y → Prop) (z : X × Y) :=
  u z.1 ≠ v z.2 ∨ e z

def part (p : X → ℝ) (u : X → C) (c : C) (x : X) := if u x = c then p x else 0
def size (p : X → ℝ) (u : X → C) (c : C) := mean p (bit fun x => u x = c)

def Fits (p : X → ℝ) (q : Y → ℝ) (u : X → C) (v : Y → C) (e : X × Y → Prop)
    (r s : ℝ) :=
  ∃ π, Joint p q π ∧ mean π (bit (outside u v)) ≤ r ∧ mean π (bit (inside u v e)) ≤ s

/-- All four conditions are tests on the input masses only. The
local term uses the unnormalized restriction to each public value. -/
structure Tests (p : X → ℝ) (q : Y → ℝ) (u : X → C) (v : Y → C) (e : X × Y → Prop)
    (r s : ℝ) : Prop where
  outer : Cuts p q (outside u v) r
  inner : Cuts p q (inside u v e) s
  both : Cuts p q (either u v e) (r+s)
  sector : ∀ c, Cuts (part p u c) (part q v c) e
    ((r + 2*s + size p u c - size q v c) / 2)

def Dual (u : X → C) (v : Y → C) (e : X × Y → Prop) (l k : ℝ)
    (a : X → ℝ) (b : Y → ℝ) :=
  ∀ x y, a x - b y ≤ l * bit (outside u v) (x,y) + k * bit (inside u v e) (x,y)

omit [Fintype X] [Fintype Y] in
theorem Dual.outer (hd : Dual u v e l k a b) {x : X} {y : Y} (h : u x ≠ v y) :
    a x - b y ≤ l := by simpa [outside,inside,bit,h] using hd x y

omit [Fintype X] [Fintype Y] in
theorem Dual.inner (hd : Dual u v e l k a b) (hk : 0 ≤ k)
    {x : X} {y : Y} (h : u x = v y) : a x - b y ≤ k := by
  by_cases he : e (x,y)
  · simpa [outside,inside,bit,h,he] using hd x y
  · exact le_trans (by simpa [outside,inside,bit,h,he] using hd x y : a x - b y ≤ 0) hk

omit [Fintype X] [Fintype Y] in
theorem Dual.free (hd : Dual u v e l k a b)
    {x : X} {y : Y} (h : u x = v y) (hn : ¬ e (x,y)) : a x ≤ b y := by
  simpa [outside,inside,bit,h,hn] using hd x y

theorem Dual.weak (hd : Dual u v e l k a b) (hj : Joint p q π) :
    mean p a - mean q b ≤ l * mean π (bit (outside u v)) + k * mean π (bit (inside u v e)) := by
  rw [← hj.left,← hj.right,← mean_sub,← mean_scale,← mean_scale,← mean_add]
  exact mean_mono hj.nn fun z => hd z.1 z.2

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
