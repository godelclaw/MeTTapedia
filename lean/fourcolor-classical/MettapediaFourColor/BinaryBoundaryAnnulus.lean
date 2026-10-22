import MettapediaFourColor.CappedAnnulusSphere
import MettapediaFourColor.CoupledCapTemplates

/-!
# Transporting a joint binary boundary signal through an annulus

The cap supplies one complete field. Its rigid boundary colour is zero;
the free observations use two and three. Each row alternates a fixed
zero/one colour with the binary signal. The fixed colour and signal are
both complemented at the next row. A collapsed cap closes the far end.
This is one construction for every row count, without stored colourings.
-/

namespace FourColor.BinaryBoundaryAnnulus

open SimpleGraph Color CappedAnnulus
set_option backward.isDefEq.respectTransparency false

abbrev Free := Fin 8
abbrev SmallCap := CappedAnnulus.Cap CoupledCapTemplates.collapsed
def Binary (c : Color) : Prop := c = c2 ∨ c = c3
instance (c : Color) : Decidable (Binary c) := by unfold Binary; infer_instance
def phase (i : ℕ) : Bool := decide (i%2 = 1)
def columnPhase (c : Column) : Bool := decide (c.val%2 = 1)
def freeIndex (c : Column) : Free := ⟨c.val/2,by omega⟩
def constant (p : Bool) : Color := if p then c0 else c1
def signal (p : Bool) (b : Color) : Color := if p then b else b+c1

theorem signal_binary : ∀ p : Bool, ∀ b : Color, Binary b → Binary (signal p b) := by
  decide +kernel
theorem constant_signal : ∀ p q : Bool, ∀ b : Color,
    Binary b → constant p ≠ signal q b := by decide +kernel
theorem constant_flip : ∀ p : Bool, constant (!p) ≠ constant p := by decide +kernel
theorem signal_flip : ∀ p : Bool, ∀ b : Color,
    Binary b → signal (!p) b ≠ signal p b := by decide +kernel
theorem signal_start : ∀ b : Color, Binary b → signal false b ≠ b := by decide +kernel
theorem constant_start : ∀ b : Color, Binary b → constant false ≠ b := by decide +kernel
theorem start_nonzero : ∀ p : Bool, ∀ b : Color, Binary b →
    (if p then constant false else signal false b) ≠ c0 := by decide +kernel

theorem adjacent_phase (i j : ℕ) (step : i + 1 = j) : phase i = !(phase j) := by
  by_cases a : i%2 = 1 <;> by_cases b : j%2 = 1 <;> simp_all [phase] <;> omega
theorem column_cycle : ∀ c d : Column, (cycleGraph 16).Adj c d →
    columnPhase c ≠ columnPhase d := by decide +kernel
theorem column_step : ∀ c d : Column, c = d+1 → columnPhase c ≠ columnPhase d := by
  decide +kernel

def rowValue (b : Free → Color) (i : ℕ) (c : Column) : Color :=
  if columnPhase c then constant (phase i) else signal (phase i) (b (freeIndex c))

variable (b : Free → Color) (binary : ∀ j, Binary (b j))

include binary in
theorem different_columns (i j : ℕ) (c d : Column)
    (different : columnPhase c ≠ columnPhase d) : rowValue b i c ≠ rowValue b j d := by
  cases hc : columnPhase c <;> cases hd : columnPhase d
  · exact (different (hc.trans hd.symm)).elim
  · simpa only [rowValue,hc,hd,Bool.false_eq_true,ite_false,ite_true] using
      (constant_signal (phase j) (phase i) (b (freeIndex c)) (binary _)).symm
  · simpa only [rowValue,hc,hd,Bool.false_eq_true,ite_false,ite_true] using
      constant_signal (phase i) (phase j) (b (freeIndex d)) (binary _)
  · exact (different (hc.trans hd.symm)).elim

include binary in
theorem same_column (i j : ℕ) (step : i + 1 = j) (c : Column) :
    rowValue b i c ≠ rowValue b j c := by
  have phases := adjacent_phase i j step
  cases h : columnPhase c
  · simpa only [rowValue,h,Bool.false_eq_true,ite_false,phases] using
      signal_flip (phase j) (b (freeIndex c)) (binary _)
  · simpa only [rowValue,h,ite_true,phases] using constant_flip (phase j)

include binary in
theorem rows_proper {n : ℕ} (u v : Row n × Column) (edge : rowAdj u v) :
    rowValue b u.1.val u.2 ≠ rowValue b v.1.val v.2 := by
  rcases u with ⟨i,c⟩
  rcases v with ⟨j,d⟩
  simp only [rowAdj] at edge
  dsimp only [Prod.fst,Prod.snd]
  rcases edge with ⟨rfl,around⟩ | ⟨step,same | diagonal⟩ | ⟨step,same | diagonal⟩
  · exact different_columns b binary _ _ _ _ (column_cycle c d around)
  · subst d; exact same_column b binary _ _ step c
  · exact different_columns b binary _ _ _ _ (column_step c d diagonal)
  · subst d; exact (same_column b binary _ _ step c).symm
  · exact (different_columns b binary _ _ _ _ (column_step d c diagonal)).symm

include binary in
theorem row_start (c : Column) : rowValue b 0 c ≠ c0 ∧ rowValue b 0 c ≠ b (freeIndex c) := by
  refine ⟨start_nonzero (columnPhase c) _ (binary _),?_⟩
  cases h : columnPhase c <;> simp only [rowValue,h,Bool.false_eq_true,ite_false,ite_true]
  · exact signal_start _ (binary _)
  · exact constant_start _ (binary _)

include binary in
theorem end_root (i : ℕ) (c : Column) : constant (!(phase i)) ≠ rowValue b i c := by
  cases h : columnPhase c <;> simp only [rowValue,h,Bool.false_eq_true,ite_false,ite_true]
  · exact constant_signal _ _ _ (binary _)
  · exact constant_flip _
include binary in
theorem end_free (i : ℕ) (c : Column) :
    signal (!(phase i)) (b (freeIndex c)) ≠ rowValue b i c := by
  cases h : columnPhase c <;> simp only [rowValue,h,Bool.false_eq_true,ite_false,ite_true]
  · exact signal_flip _ _ (binary _)
  · exact (constant_signal _ _ _ (binary _)).symm

def portIndex (v : SmallCap) (nonzero : v ≠ 0) : Free := ⟨v.val-1,by
  have bound : v.val < 9 := v.isLt
  have nz : v.val ≠ 0 := fun h => nonzero (Fin.ext h)
  omega⟩
def rightValue (n : ℕ) (v : SmallCap) : Color :=
  if h : v = 0 then constant (!(phase n)) else signal (!(phase n)) (b (portIndex v h))

theorem small_graph : ∀ u v : SmallCap, CoupledCapTemplates.collapsed.graph.Adj u v ↔
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by decide +kernel
theorem small_attachment : ∀ v : SmallCap, ∀ h : v ≠ 0, ∀ c : Column,
    CoupledCapTemplates.collapsed.attach true v c → portIndex v h = freeIndex c := by
  decide +kernel

include binary in
theorem right_proper (n : ℕ) (u v : SmallCap)
    (edge : CoupledCapTemplates.collapsed.graph.Adj u v) : rightValue b n u ≠ rightValue b n v := by
  rcases (small_graph u v).mp edge with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simpa [rightValue,h] using
      constant_signal (!(phase n)) (!(phase n)) (b (portIndex v h)) (binary _)
  · simpa [rightValue,h] using
      (constant_signal (!(phase n)) (!(phase n)) (b (portIndex u h)) (binary _)).symm

include binary in
theorem right_row (n : ℕ) (v : SmallCap) (c : Column)
    (attached : CoupledCapTemplates.collapsed.attach true v c) :
    rightValue b n v ≠ rowValue b n c := by
  by_cases zero : v = 0
  · subst v
    exact end_root b binary n c
  · have index := small_attachment v zero c attached
    simpa only [rightValue,dite_eq_right zero,index] using end_free b binary n c

def colouring (A : CapData) (capField : A.graph.Coloring Color)
    (profile : ∀ v c, A.attach false v c → capField v = c0 ∨ capField v = b (freeIndex c))
    (n : ℕ) : (CappedAnnulus.graph A CoupledCapTemplates.collapsed n).Coloring Color := by
  let value : CappedAnnulus.Vertex A CoupledCapTemplates.collapsed n → Color
    | .inl (.inl v) => capField v
    | .inl (.inr v) => rightValue b n v
    | .inr (i,c) => rowValue b i.val c
  have left_row (v : CappedAnnulus.Cap A) (i : Row n) (c : Column)
      (at_first : i.val = 0) (attached : A.attach false v c) : capField v ≠ rowValue b i.val c := by
    rw [at_first]
    rcases profile v c attached with eq | eq
    · rw [eq]; exact (row_start b binary c).1.symm
    · rw [eq]; exact (row_start b binary c).2.symm
  refine .mk value ?_
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact capField.valid edge
  · exact edge.elim
  · exact left_row u j d edge.1 edge.2
  · exact edge.elim
  · exact right_proper b binary n u v edge
  · change rightValue b n u ≠ rowValue b j.val d
    rw [edge.1]
    exact right_row b binary n u d edge.2
  · exact (left_row v i c edge.1 edge.2).symm
  · change rowValue b i.val c ≠ rightValue b n v
    rw [edge.1]
    exact (right_row b binary n v c edge.2).symm
  · exact rows_proper b binary (i,c) (j,d) edge

/-- Two complete cap witnesses compose when their observations match
one shared signal. Actual consumers must independently construct them. -/
def assemble (A B : CapData) (left : A.graph.Coloring Color) (right : B.graph.Coloring Color)
    (n : ℕ)
    (left_profile : ∀ v c, A.attach false v c → left v = c0 ∨ left v = b (freeIndex c))
    (right_profile : ∀ v c, B.attach true v c →
      right v = constant (!(phase n)) ∨ right v = signal (!(phase n)) (b (freeIndex c))) :
    (CappedAnnulus.graph A B n).Coloring Color := by
  let value : CappedAnnulus.Vertex A B n → Color
    | .inl (.inl v) => left v
    | .inl (.inr v) => right v
    | .inr (i,c) => rowValue b i.val c
  have left_row (v : CappedAnnulus.Cap A) (i : Row n) (c : Column)
      (at_first : i.val = 0) (attached : A.attach false v c) : left v ≠ rowValue b i.val c := by
    rw [at_first]
    rcases left_profile v c attached with eq | eq
    · rw [eq]; exact (row_start b binary c).1.symm
    · rw [eq]; exact (row_start b binary c).2.symm
  have right_row (v : CappedAnnulus.Cap B) (i : Row n) (c : Column)
      (at_last : i.val = n) (attached : B.attach true v c) : right v ≠ rowValue b i.val c := by
    rw [at_last]
    rcases right_profile v c attached with eq | eq
    · rw [eq]; exact end_root b binary n c
    · rw [eq]; exact end_free b binary n c
  refine .mk value ?_
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact left.valid edge
  · exact edge.elim
  · exact left_row u j d edge.1 edge.2
  · exact edge.elim
  · exact right.valid edge
  · exact right_row u j d edge.1 edge.2
  · exact (left_row v i c edge.1 edge.2).symm
  · exact (right_row v i c edge.1 edge.2).symm
  · exact rows_proper b binary (i,c) (j,d) edge

def leftValue (v : SmallCap) : Color := if h : v = 0 then c0 else b (portIndex v h)

include binary in
def leftField : CoupledCapTemplates.collapsed.graph.Coloring Color := .mk (leftValue b) (by
  intro u v edge
  have nonzero : ∀ c : Color, Binary c → c0 ≠ c := by decide +kernel
  rcases (small_graph u v).mp edge with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simpa [leftValue,h] using nonzero _ (binary (portIndex v h))
  · simpa [leftValue,h] using (nonzero _ (binary (portIndex u h))).symm)

theorem collapsed_sides : ∀ v : SmallCap, ∀ c : Column,
    CoupledCapTemplates.collapsed.attach false v c ↔
      CoupledCapTemplates.collapsed.attach true v c := by decide +kernel

include binary in
theorem left_profile (v : SmallCap) (c : Column)
    (attached : CoupledCapTemplates.collapsed.attach false v c) :
    leftField b binary v = c0 ∨ leftField b binary v = b (freeIndex c) := by
  by_cases zero : v = 0
  · subst v; exact Or.inl rfl
  · have index := small_attachment v zero c ((collapsed_sides v c).mp attached)
    exact Or.inr (by change leftValue b v = _; simp only [leftValue,dite_eq_right zero,index])

def terminalField (n : ℕ) :
    (CappedAnnulus.graph CoupledCapTemplates.collapsed
      CoupledCapTemplates.collapsed n).Coloring Color :=
  colouring b binary CoupledCapTemplates.collapsed (leftField b binary) (left_profile b binary) n

theorem terminal_left (n : ℕ) (v : SmallCap) :
    terminalField b binary n (.inl (.inl v)) = leftValue b v := rfl
theorem terminal_right (n : ℕ) (v : SmallCap) :
    terminalField b binary n (.inl (.inr v)) = rightValue b n v := rfl
theorem terminal_row (n : ℕ) (i : Row n) (c : Column) :
    terminalField b binary n (.inr (i,c)) = rowValue b i.val c := rfl

theorem phase_add_two (n : ℕ) : phase (n+2) = phase n := by simp [phase]
theorem phase_succ (n : ℕ) : phase (n+1) = !(phase n) := by
  have h := adjacent_phase n (n+1) rfl
  rw [h]
  simp only [Bool.not_not]

end FourColor.BinaryBoundaryAnnulus
