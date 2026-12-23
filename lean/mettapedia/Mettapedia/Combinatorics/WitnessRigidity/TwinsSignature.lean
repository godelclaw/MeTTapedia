import Mettapedia.Combinatorics.WitnessRigidity.NormalSpacePairs

/-!
# Parity signatures of two trits
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace


/-- The nonzero labels of the two active readings, counted modulo two.
The empty signature is `some 0`, and `none` denotes both labels. -/
def signature (m n v l : F) : Option F :=
  if n = 0 ∧ v = 0 then some 0
  else if n = 0 ∨ v = 0 then
    if m = 0 then some 0 else if l = 0 then none else some (-l)
  else some (l + n*v*m)

def readPair (t m n v l : F) : ZMod 2 :=
  color t (l+m) (n+v) + color t (l-m) (n-v)

def decode (t : F) (z : Option F) : ZMod 2 :=
  match z with
  | none => 1
  | some a => hit t a

theorem readPair_eq : ∀ t m n v l : F, t ≠ 0 →
    readPair t m n v l = decode t (signature m n v l) := by decide

theorem recognize {a b : Option F} (h : ∀ t : F, t ≠ 0 → decode t a + decode t b = 0) :
    a = b := by
  revert a b
  decide

abbrev Triple := F × F × F

def same (m n : F) (u v : Triple) (x y l k : F) : Bool :=
  signature (m + x * (x*u.1 + y*u.2.2)) n (x*v.1 + y*v.2.2) l ==
    signature (m + y * (x*u.2.2 + y*u.2.1)) n (x*v.2.2 + y*v.2.1) k

def anyT (p : F → Bool) := p 0 || p 1 || p 2

theorem anyT_of {p : F → Bool} (x : F) (h : p x) : anyT p := by
  have e : x = 0 ∨ x = 1 ∨ x = 2 := (by decide : ∀ t : F, t = 0 ∨ t = 1 ∨ t = 2) x
  rcases e with rfl|rfl|rfl <;> simp [anyT,h]

def fits (m n : F) (u v : Triple) : Bool :=
  anyT fun p => anyT fun r => same m n u v 1 0 p r &&
   anyT fun q => anyT fun s => same m n u v 0 1 q s &&
    same m n u v 1 1 (p+q) (r+s) && same m n u v 1 (-1) (p-q) (r-s)

theorem fits_of {m n : F} {u v : Triple} (p q r s : F)
    (h : ∀ x y, same m n u v x y (x*p+y*q) (x*r+y*s)) : fits m n u v := by
  refine anyT_of p (anyT_of r (Bool.and_eq_true_iff.mpr ⟨?_,anyT_of q (anyT_of s ?_)⟩))
  · simpa using h 1 0
  simp only [Bool.and_eq_true_iff]
  exact ⟨⟨by simpa using h 0 1, by simpa using h 1 1⟩,by simpa [sub_eq_add_neg] using h 1 (-1)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Twins
