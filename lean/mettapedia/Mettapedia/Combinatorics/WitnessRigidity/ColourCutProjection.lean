import Mettapedia.Combinatorics.WitnessRigidity.ColourCutPlanes
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutMasks

/-!
# Projection certificates for the rank upper bound

Only internal edges need to be tested. The given words must cover
every proper assignment on the selected side. Two bits per position
enumerate all colours, with one colour encoded twice. An arbitrary
spacing of the samples lets the rank and projection checks read the
same representation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut
open DynamicCover PeelTable

variable {V : Type*} [DecidableEq V]

def patterns (l : List V) : Planes V :=
  fun v => (stripe (l.idxOf v) (2*l.length), stripe (l.length+l.idxOf v) (2*l.length))

theorem patterns_all (l : List V) (x : V → Colour) :
    ∃ a < 2^(2*l.length), ∀ v ∈ l, read (patterns l) a v = x v := by
  let c (j : ℕ) := (l[j]?.map x).getD 0
  let b (i : ℕ) := if i < l.length then decide (c i = 0) else decide (c (i-l.length) = 1)
  obtain ⟨a, ha, e⟩ := complete (2*l.length) b
  refine ⟨a, ha, fun v hv => ?_⟩
  have lt := List.idxOf_lt_length_iff.mpr hv
  have ce : c (l.idxOf v) = x v := by simp [c, List.getElem?_idxOf hv]
  simp only [read, patterns, e (l.idxOf v) (by omega),
    e (l.length + l.idxOf v) (by omega), b, lt, ↓reduceIte, ce,
    Nat.not_lt_of_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact (show ∀ z : Colour, colour (decide (z = 0)) (decide (z = 1)) = z by decide) _

def agreement (l : List V) (T : Planes V) (i : ℕ) : ℕ :=
  let base := ones (2*l.length)
  base ^^^ unionBits (fun v => diff base (constant base i (T v)) (patterns l v)) l

theorem agreement_iff {a : ℕ} {l : List V} (ha : a < 2^(2*l.length))
    (T : Planes V) (i : ℕ) :
    (agreement l T i).testBit a = true ↔ ∀ v ∈ l, read T i v = read (patterns l) a v := by
  have ok := ones_bit ha
  have e (v : V) :
      (diff (ones (2*l.length)) (constant (ones (2*l.length)) i (T v)) (patterns l v)).testBit a =
        true ↔ read T i v ≠ read (patterns l) a v := by
    rw [diff_bit ok]
    cases p : (T v).1.testBit i <;> cases q : (T v).2.testBit i <;>
      simp [read, constant, p, q, ok]
  rw [agreement, Nat.testBit_xor, ok, Bool.true_xor, Bool.not_eq_true']
  rw [Bool.eq_false_iff, ne_eq, unionBits_iff]
  simp [e]

def internal (E : Edges V) (s : V → Bool) := E.filter fun e => s e.1 && s e.2

def completeSamples (E : Edges V) (s : V → Bool) (l : List V) (T : Planes V) (d n : ℕ) :=
  let ok := valid (ones (2*l.length)) (patterns l) (internal E s)
  let represented := unionBits (fun i => agreement l T (d*i)) (List.range n)
  ok &&& represented == ok

theorem completeSamples_sound {E : Edges V} {s : V → Bool} {l : List V} {T : Planes V} {d n : ℕ}
    (keep : ∀ v, s v = true → v ∈ l) (h : completeSamples E s l T d n = true) :
    Covers (Proper (adj E)) s (fun i : Fin n => read T (d*i)) := by
  intro x hx
  obtain ⟨a, ha, good⟩ := patterns_all l x
  have validAt : (valid (ones (2*l.length)) (patterns l) (internal E s)).testBit a = true := by
    refine (valid_bit ..).mpr ⟨ones_bit ha, fun u v uv => ?_⟩
    obtain ⟨e, both⟩ := List.mem_filter.mp uv
    obtain ⟨hu, hv⟩ := Bool.and_eq_true _ _ |>.mp both
    rw [good u (keep _ hu), good v (keep _ hv)]
    exact hx _ _ e
  unfold completeSamples at h
  dsimp only at h
  have test := congrArg (fun z : ℕ => z.testBit a) (eq_of_beq h)
  simp only [Nat.testBit_and, validAt, Bool.true_and] at test
  obtain ⟨i, hi, hit⟩ := (unionBits_iff ..).mp test
  exact ⟨⟨i,List.mem_range.mp hi⟩, fun v hv =>
    ((agreement_iff ha _ _).mp hit _ (keep _ hv)).trans (good _ (keep _ hv))⟩

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut
