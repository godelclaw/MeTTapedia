import MettapediaFourColor.StripSymbolicRepair

/-!
# Evaluating source joins through finite relation tables

Each ear join keeps its two surviving colours and the same common witness.
Materializing the sixteen Boolean entries avoids repeated expansion of
earlier joins. The interpretation theorem is uniform over boundary colours
and proves equivalence with the existing source reconstruction relation.
These are computed relation tables, not stored colouring witnesses.
-/

namespace FourColor.StripSourceDecision

open Color StripResponseSummary StripSourceExtension

abbrev Table := List Bool

def colours : List Color := [c0,c1,c2,c3]

def position : Color → ℕ
  | c0 => 0 | c1 => 1 | c2 => 2 | c3 => 3

def pack (r : Color → Color → Bool) : Table :=
  colours.flatMap fun a => colours.map (r a)

def read (r : Table) (a b : Color) : Bool :=
  (r[position a * 4 + position b]?).getD false

theorem read_pack (r : Color → Color → Bool) (a b : Color) :
    read (pack r) a b = r a b := by
  cases a <;> cases b <;> simp [read, pack, colours, position]

def apart : Table := pack fun a b => decide (a ≠ b)

theorem apart_correct (a b : Color) : read apart a b = true ↔ a ≠ b := by
  simp [apart, read_pack]

def transpose (r : Table) : Table := pack fun a b => read r b a

theorem read_transpose (r : Table) (a b : Color) :
    read (transpose r) a b = read r b a := by
  simp [transpose, read_pack]

def combine (b : Boundary) (u v e : Fin 8) (r s : Table) : Table :=
  pack fun a c => decide (join (unary b u) (unary b v) (unary b e)
    (fun a d => read r a d = true) (fun d c => read s d c = true) a c)

theorem combine_correct (b : Boundary) (u v e : Fin 8) (r s : Table)
    (R S : Color → Color → Prop)
    (hr : ∀ a c, read r a c = true ↔ R a c)
    (hs : ∀ a c, read s a c = true ↔ S a c) (a c : Color) :
    read (combine b u v e r s) a c = true ↔
      join (unary b u) (unary b v) (unary b e) R S a c := by
  rw [combine, read_pack, decide_eq_true_eq]
  simp only [join, hr, hs]

def t0 (b : Boundary) := combine b 1 3 0 apart apart
def t1 (b : Boundary) := combine b 1 2 3 (t0 b) apart
def t2 (b : Boundary) := combine b 2 4 1 (transpose (t1 b)) apart
def t3 (b : Boundary) := combine b 2 6 4 (t2 b) apart
def t4 (b : Boundary) := combine b 5 6 2 apart (t3 b)
def t5 (b : Boundary) := combine b 6 7 5 (transpose (t4 b)) apart

theorem t0_correct (b : Boundary) (a c : Color) :
    read (t0 b) a c = true ↔ r0 b a c :=
  combine_correct b 1 3 0 apart apart _ _ apart_correct apart_correct a c

theorem t1_correct (b : Boundary) (a c : Color) :
    read (t1 b) a c = true ↔ r1 b a c :=
  combine_correct b 1 2 3 (t0 b) apart _ _ (t0_correct b) apart_correct a c

theorem t2_correct (b : Boundary) (a c : Color) :
    read (t2 b) a c = true ↔ r2 b a c := by
  apply combine_correct
  · intro x y
    rw [read_transpose]
    exact t1_correct b y x
  · exact apart_correct

theorem t3_correct (b : Boundary) (a c : Color) :
    read (t3 b) a c = true ↔ r3 b a c :=
  combine_correct b 2 6 4 (t2 b) apart _ _ (t2_correct b) apart_correct a c

theorem t4_correct (b : Boundary) (a c : Color) :
    read (t4 b) a c = true ↔ r4 b a c :=
  combine_correct b 5 6 2 apart (t3 b) _ _ apart_correct (t3_correct b) a c

theorem t5_correct (b : Boundary) (a c : Color) :
    read (t5 b) a c = true ↔ r5 b a c := by
  apply combine_correct
  · intro x y
    rw [read_transpose]
    exact t4_correct b y x
  · exact apart_correct

def accepts (b : Boundary) : Bool := decide (∃ a c, read (t5 b) a c = true)

theorem accepts_correct (b : Boundary) :
    accepts b = true ↔ ∃ a c, r5 b a c := by
  simp [accepts, t5_correct]

def direct (et : List Color) : Bool :=
  decide (trace (List.ofFn (StripSymbolicRepair.readBoundary et)) = et ∧
    ProperBoundary (StripSymbolicRepair.readBoundary et)) &&
      accepts (StripSymbolicRepair.readBoundary et)

theorem direct_correct (et : List Color) :
    direct et = true ↔ StripSymbolicRepair.Direct et := by
  simp only [direct, Bool.and_eq_true, decide_eq_true_eq, accepts_correct,
    StripSymbolicRepair.Direct]
  tauto

end FourColor.StripSourceDecision
