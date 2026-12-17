import Mettapedia.Combinatorics.WitnessRigidity.SpinEquations
import Mettapedia.Combinatorics.WitnessRigidity.DecoderWidth

/-!
# Verifying simultaneous quadratic reconstructions

A packet supplies binary columns on the input patterns and a signed
quadratic polynomial for each desired output. The verifier compares
the computed signs on every pattern selected by the input polynomial
and the optional pin. It checks nothing on the unused patterns.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed

open Observation

structure Packet where
  columns : List ℕ
  polys : List ℕ

/-- Space the bits of a column for the ternary mask arithmetic.
The verifier accepts arbitrary mask proposals. -/
def spread (d x : ℕ) : ℕ :=
  (x ||| (x <<< (8*d))) &&& ((((1 <<< 1152)-1) / ((1 <<< (9*d))-1)) * ((1 <<< d)-1))

def expand (x : ℕ) : ℕ :=
  let v := spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32 (spread 64 x))))))
  v ||| (v <<< 1152)

def Packet.column (p : Packet) (w i : ℕ) :=
  if i < w then expand (p.columns[i]?.getD 0) else 0

def Packet.masks (p : Packet) (w i : ℕ) : Mask :=
  ⟨full ^^^ p.column w i,p.column w i⟩

def Packet.encode (p : Packet) (w k : ℕ) : Finset (Fin w) :=
  univ.filter fun i => (p.column w i.val).testBit (9*k)

def signedInput {w : ℕ} (x : Finset (Fin w)) (i : ℕ) : F :=
  if h : i < w then spin ⟨i,h⟩ x else 1

variable {n t j r k w : ℕ} {p : Packet}

theorem Packet.correct_input (p : Packet) (h : k < 2^8) (w i : ℕ) :
    At (p.masks w i) k (signedInput (p.encode w k) i) := by
  by_cases a : i < w
  · cases e : (p.column w i).testBit (9*k) <;>
      simp [At,masks,Nat.testBit_xor,full_bit h,signedInput,a,spin,encode,e] <;> decide
  simp [At,masks,column,signedInput,a,full_bit h]
  decide

def gate (u : ℕ) (x : Mask) : Mask := ⟨x.pos &&& u,x.neg &&& u⟩

def selected (n t j : ℕ) :=
  marks (eval n t axis) &&& (if j < n then (axis j).pos else full)

/-- n active slots, pin slot j to +1 when j < n, reproduce the
first r signs including any additional independent input. -/
def Packet.verifies (p : Packet) (n t j r w : ℕ) : Bool :=
  (List.range r).all fun i =>
    (gate (selected n t j) (eval (w+1) (p.polys[i]?.getD 0) (p.masks w))).same
      (gate (selected n t j) (axis i))

theorem gate_at {x : Mask} {a : F} {u : ℕ} (h : At x k a) (hu : u.testBit (9*k) = true) :
    At (gate u x) k a := by
  simp [At,gate,Nat.testBit_and,hu,h.1,h.2]

theorem selected_bit (v : ℕ → F) (hk : k < 2^8) (hn : n ≤ 8)
    (agree : ∀ i < n, signAt k i = v i) (live : eval n t v ≠ 0)
    (pin : j < n → v j = 1) : (selected n t j).testBit (9*k) = true := by
  have a (i) (hi : i < n) : At (axis i) k (v i) := by
    rw [← agree i hi]
    exact axis_at (hi.trans_le hn) hk
  have b := eval_at (t := t) a
  rw [selected,Nat.testBit_and,b.marks,decide_eq_true live,Bool.true_and]
  split
  · rename_i h
    rw [(a _ h).1,pin h,decide_eq_true rfl]
  exact full_bit hk

theorem Packet.sound (ok : p.verifies n t j r w = true) (hk : k < 2^8)
    (a : (selected n t j).testBit (9*k) = true) (hr : r ≤ 8) {i : ℕ} (hi : i < r) :
    eval (w+1) (p.polys[i]?.getD 0) (signedInput (p.encode w k)) = signAt k i := by
  have e := Mask.eq_of_same (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  have b := gate_at (axis_at (hi.trans_le hr) hk) a
  rw [← e] at b
  exact (gate_at (eval_at (fun u _ => p.correct_input hk w u)) a).unique b

theorem Packet.recover {X : Type*} (labels : X → ℕ) (v : X → ℕ → F)
    (ok : p.verifies n t j r w = true) (le : n ≤ r) (hr : r ≤ 8)
    (small : ∀ x, labels x < 2^8) (agree : ∀ x i, i < r → signAt (labels x) i = v x i)
    (live : ∀ x, eval n t (v x) ≠ 0) (pin : ∀ x, j < n → v x j = 1) {i : ℕ} (hi : i < r) :
    (fun x => v x i) ∈ power (bits F (fun x => p.encode w (labels x))) 2 := by
  apply power_bits.mpr
  refine ⟨fun z => eval (w+1) (p.polys[i]?.getD 0) (signedInput z),eval_cost ?_ _,?_⟩
  · intro l _
    by_cases h : l < w
    · simp only [signedInput,h,dite_eq_left]
      exact (spin_linear _).cost
    simp only [signedInput,h,dite_eq_right,not_false_eq_true]
    exact Cost.one.mono (by decide)
  intro x
  have sel := selected_bit (v x) (small x) (le.trans hr)
    (fun i e => agree x i (e.trans_le le)) (live x) (pin x)
  exact (agree x i hi).symm.trans (Packet.sound ok (small x) sel hr hi).symm

end Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed
