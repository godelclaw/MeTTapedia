import Mettapedia.Combinatorics.WitnessRigidity.PortLineCompare

/-!
# Unique prefixes of the parity scan expressed by triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} {m : ℕ} {s : Slots I I m}

variable {z : Bits (Site I m)} {i : I} {a b : Bool}

def addRows {Y : Type} (u v t : Y) : Grid Y (Bool × Bool) :=
  fun p => triple (u,!p.1) (v,!p.2) (t,xor p.1 p.2)

theorem add_iff {Y : Type} (u v t : Y) (y : Bits Y) :
    models (addRows u v t) y ↔ y t = xor (y u) (y v) := by
  constructor
  · intro h
    have hh := (triple_iff ..).mp (h (y u,y v))
    simpa [holds] using hh
  intro h p
  apply (triple_iff ..).mpr
  by_cases hu : y u = p.1
  · by_cases hv : y v = p.2
    · exact .inr (.inr (by simp [holds,h,hu,hv]))
    exact .inr (.inl (by simp [holds,Bool.eq_not_iff,hv]))
  exact .inl (by simp [holds,Bool.eq_not_iff,hu])

def neighborAt (s : Slots I I m) (i : I) (a : Addr) (t : Fin m) : Site I m :=
  match s i t with
  | none => none
  | some j => bitAt j a

def nextRows (s : Slots I I m) (i : I) (a : Addr) (t : Fin m) :
    Grid (Site I m) (Bool × Bool) :=
  addRows (prefixAt i a t.castSucc) (neighborAt s i a t) (prefixAt i a t.succ)

def Reads (s : Slots I I m) (z : Bits (Site I m)) :=
  z none = true ∧ (∀ i a, z (prefixAt i a 0) = false) ∧
    ∀ i a t, models (nextRows s i a t) z

theorem neighbor (s : Slots I I m) (h : z none = true) (i : I) (a : Addr) (t : Fin m) :
    z (neighborAt s i a t) = word s (fun j => data z j a) i t := by
  unfold neighborAt word
  cases s i t
  · exact h
  rfl

theorem read_eq (h : Reads s z) (i : I) (a : Addr) (t : Fin (m+1)) :
    z (prefixAt i a t) = parity (word s (fun j => data z j a) i) t := by
  induction t using Fin.induction with
  | zero => rw [parity_zero,h.2.1]
  | succ t ih =>
    rw [parity_step,← ih,← neighbor s h.1]
    exact (add_iff ..).mp (h.2.2 i a t)

theorem wire_reads (s : Slots I I m) (y : I → Byte) : Reads s (wire s y) := by
  refine ⟨rfl,fun _ _ => parity_zero _,fun i a t => ?_⟩
  rw [nextRows,add_iff,neighbor (z := wire s y) s (by rfl),data_wire]
  exact parity_step _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
