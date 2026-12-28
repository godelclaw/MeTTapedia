import Mettapedia.Combinatorics.WitnessRigidity.ProbeRows

/-!
# A prefix representation of ordinary Boolean formulas
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {C D I Y R : Type*}

inductive Tag (Y : Type*)
  | atom (y : Y)
  | bit
  | neg
  | meet
  | join
  deriving Fintype

inductive Form (Y C : Type*)
  | atom (i : Y)
  | bit (b : C)
  | neg (a : Form Y C)
  | meet (a b : Form Y C)
  | join (a b : Form Y C)

namespace Form

def eval (v : C → Bool) (y : Bits Y) : Form Y C → Bool
  | atom i => y i
  | bit b => v b
  | neg a => !(a.eval v y)
  | meet a b => a.eval v y && b.eval v y
  | join a b => a.eval v y || b.eval v y

def map (f : C → D) : Form Y C → Form Y D
  | atom i => atom i
  | bit b => bit (f b)
  | neg a => neg (a.map f)
  | meet a b => meet (a.map f) (b.map f)
  | join a b => join (a.map f) (b.map f)

def word (z : C) : Form Y C → List (Tag Y × C)
  | atom i => [(.atom i,z)]
  | bit b => [(.bit,b)]
  | neg a => (.neg,z) :: a.word z
  | meet a b => (.meet,z) :: (a.word z ++ b.word z)
  | join a b => (.join,z) :: (a.word z ++ b.word z)

def size : Form Y C → ℕ
  | atom _ | bit _ => 1
  | neg a => a.size + 1
  | meet a b | join a b => a.size + b.size + 1

theorem eval_map (f : C → D) (v : D → Bool) (y : Bits Y) (a : Form Y C) :
    (a.map f).eval v y = a.eval (v ∘ f) y := by
  induction a <;> simp [eval,map, *]

theorem word_map (f : C → D) (z : C) (a : Form Y C) :
    (a.map f).word (f z) = (a.word z).map (fun c => (c.1,f c.2)) := by
  induction a <;> simp [word,map, *]

@[simp] theorem word_length (z : C) (a : Form Y C) :
    (a.word z).length = a.size := by
  induction a <;> simp [word,size, *]

/-- Prefix freeness including the parser remainder. -/
theorem parse {a b : Form Y C} {z : C} {l m : List (Tag Y × C)}
    (h : Agree (a.word z ++ l) (b.word z ++ m)) : a = b ∧ Agree l m := by
  induction a generalizing b l m with
  | atom i =>
    cases b <;> simp [word,agree_cons] at h ⊢
    exact h
  | bit c =>
    cases b <;> simp [word,agree_cons] at h ⊢
    exact h
  | neg a ih =>
    cases b <;> simp [word,agree_cons] at h ⊢
    exact ih h
  | meet a c iha ihb =>
    cases b <;> simp [word,agree_cons] at h ⊢
    obtain ⟨rfl,h'⟩ := iha h
    obtain ⟨rfl,h''⟩ := ihb h'
    exact ⟨⟨rfl,rfl⟩,h''⟩
  | join a c iha ihb =>
    cases b <;> simp [word,agree_cons] at h ⊢
    obtain ⟨rfl,h'⟩ := iha h
    obtain ⟨rfl,h''⟩ := ihb h'
    exact ⟨⟨rfl,rfl⟩,h''⟩

def code (e : Tag Y ↪ Bits R) (n : ℕ) (a : Form Y Bool) :=
  pack e n (a.word false)

theorem inj {e : Tag Y ↪ Bits R} {n : ℕ} {a b : Form Y Bool}
    (ha : a.size ≤ n) (h : a.code e n = b.code e n) : a = b := by
  have he := agree_of_pack h (by simpa using ha)
  exact (parse (a := a) (b := b) (z := false) (l := []) (m := []) (by simpa using he)).1

end Form

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
