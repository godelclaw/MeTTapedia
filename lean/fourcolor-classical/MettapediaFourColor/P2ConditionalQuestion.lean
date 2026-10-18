import MettapediaFourColor.P2Conditional

/-! # One adjacent-pentagon law for complete families of recognition questions -/

namespace FourColor.P2Conditional

open Hypermap

/-- Questions whose first recorded face is the current face. Doubled moves
record a shifted face and therefore do not satisfy this predicate. -/
def BaseFive : Question → Prop
  | .ask1 qa | .askL qa _ | .askR qa _ | .askLR qa _ _ => qa = .qa5
  | _ => False

instance (q : Question) : Decidable (BaseFive q) := by
  cases q <;> unfold BaseFive <;> infer_instance

def hit (qa : QArity) (q : Question) : Bool := decide (qa = .qa5 ∧ BaseFive q)

/-- Every branch keeps its shared current observation. No independent
possibility sets are substituted for the original fitted question. -/
def questionCheck : Question → Bool
  | .ask0 | .ask1 _ => false
  | .askL qa q | .askR qa q | .askLL qa q | .askRR qa q =>
      hit qa q || questionCheck q
  | .askLR qa l r => hit qa l || hit qa r || questionCheck l || questionCheck r

def quizCheck (q : Quiz) : Bool :=
  decide (BaseFive q.fst ∧ BaseFive q.snd) || questionCheck q.fst || questionCheck q.snd

theorem baseFive_arity {D : Type} [Finite D] {G : Hypermap D} {q : Question} {x : D}
    (five : BaseFive q) (fit : G.Fitq x q) : G.arity x = 5 := by
  cases q <;> simp only [BaseFive] at five
  all_goals first | contradiction | subst_vars
  all_goals
    have head := congrArg (fun l : List ℕ => l.headD 0) fit
    simpa [Hypermap.Fitq, Question.flat, Hypermap.walkq, QArity.toNat] using head.symm

private theorem adj_qstepL {D : Type} [Finite D] {G : Hypermap D}
    (plain : G.Plain) (x : D) : G.Adj x (G.qstepL x) := by
  apply plain.adj_symm
  exact (G.adj_congr_right (G.cface_edge_node x) _).mp
    (G.adj_node (G.edge (G.node x)))

private theorem adj_qstepR {D : Type} [Finite D] {G : Hypermap D}
    (plain : G.Plain) (cubic : G.Cubic) (x : D) : G.Adj x (G.qstepR x) := by
  apply (G.adj_congr_left (G.cface_face x) _).mpr
  have adj := G.adj_node (G.qstepR x)
  rwa [Hypermap.qstepR, G.node_node_edge plain cubic] at adj

private theorem hit_excluded (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) {qa : QArity} {q : Question} {x y : D}
    (head : qa.toNat = G.arity x) (fit : G.Fitq y q) (adj : G.Adj x y)
    (checked : hit qa q = true) : False := by
  obtain ⟨rfl, five⟩ := of_decide_eq_true checked
  exact no_adjacent law minimal head.symm (baseFive_arity five fit) adj

/-- An actual fitted question carrying a checked adjacent pentagon pair is
excluded by the single law, at every depth and in either walking direction. -/
theorem question_excluded (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (q : Question) :
    ∀ x, questionCheck q = true → ¬ G.Fitq x q := by
  induction q with
  | ask0 => intro x checked; cases checked
  | ask1 qa => intro x checked; cases checked
  | askL qa q ih =>
    intro x checked fit
    have parts : qa.toNat = G.arity x ∧ G.Fitq (G.qstepL x) q := by
      simpa [Hypermap.Fitq, Question.flat, Hypermap.walkq] using fit
    rcases Bool.or_eq_true_iff.mp checked with paired | nested
    · exact hit_excluded law minimal parts.1 parts.2 (adj_qstepL minimal.plain x) paired
    · exact ih _ nested parts.2
  | askR qa q ih =>
    intro x checked fit
    obtain ⟨head, tail⟩ := (G.fitq_askR _ _ _).mp fit
    rcases Bool.or_eq_true_iff.mp checked with paired | nested
    · exact hit_excluded law minimal head tail
        (adj_qstepR minimal.plain minimal.cubic x) paired
    · exact ih _ nested tail
  | askLL qa q ih =>
    intro x checked fit
    have parts : qa.toNat = G.arity (G.edge (G.node (G.qstepL x))) ∧
        G.Fitq (G.qstepL (G.qstepL x)) q := by
      simpa [Hypermap.Fitq, Question.flat, Hypermap.walkq] using fit
    rcases Bool.or_eq_true_iff.mp checked with paired | nested
    · exact hit_excluded law minimal parts.1 parts.2
        (minimal.plain.adj_symm (G.adj_node _)) paired
    · exact ih _ nested parts.2
  | askRR qa q ih =>
    intro x checked fit
    have parts : qa.toNat = G.arity (G.qstepR x) ∧
        G.Fitq (G.qstepR (G.qstepR x)) q := by
      simpa [Hypermap.Fitq, Question.flat, Hypermap.walkq] using fit
    rcases Bool.or_eq_true_iff.mp checked with paired | nested
    · exact hit_excluded law minimal parts.1 parts.2
        (adj_qstepR minimal.plain minimal.cubic _) paired
    · exact ih _ nested parts.2
  | askLR qa l r ihl ihr =>
    intro x checked fit
    obtain ⟨head, left, right⟩ := (G.fitq_askLR _ _ _ _).mp fit
    simp only [questionCheck, Bool.or_eq_true] at checked
    rcases checked with ((paired | paired) | nested) | nested
    · exact hit_excluded law minimal head left (adj_qstepL minimal.plain x) paired
    · exact hit_excluded law minimal head right
        (adj_qstepR minimal.plain minimal.cubic x) paired
    · exact ihl _ nested left
    · exact ihr _ nested right

/-- The complete two-ended quiz supplies one common ambient reading. -/
theorem quiz_excluded (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (q : Quiz) (checked : quizCheck q = true)
    (x : D) : ¬ G.Fitqz x q := by
  intro fit
  obtain ⟨left, right⟩ := (G.fitqz_iff x q).mp fit
  simp only [quizCheck, Bool.or_eq_true] at checked
  rcases checked with (paired | nested) | nested
  · obtain ⟨first, second⟩ := of_decide_eq_true paired
    exact no_adjacent law minimal (baseFive_arity first left)
      (baseFive_arity second right) (G.adj_edge x)
  · exact question_excluded law minimal q.fst x nested left
  · exact question_excluded law minimal q.snd (G.edge x) nested right

end FourColor.P2Conditional
