import FourColor.RedpartSound
import FourColor.FourColorTheorem

/-!
# Adjacent pentagons as an explicit conditional reduction

The hypothesis in this file excludes adjacent pentagonal faces from a
minimal counterexample. It is not proved here. Its seven small recognition
quizzes are sound for actual embedded maps and can be combined with any
specified list of retained reducible configurations. No original catalogue
reducibility certificate or complete Four Colour theorem is used.

The quiz and minimal-counterexample infrastructure is due to Gonthier and
Werner, as formalized in Lean by Chris Emery, following Robertson, Sanders,
Seymour and Thomas.
-/

namespace FourColor.P2Conditional

open Hypermap

/-- The proposed reduction law, stated only in its required minimal-map form.
The two faces are read across the same actual edge. -/
def P2Law : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D), G.MinimalCounterExample →
    ∀ x : D, G.arity x = 5 → G.arity (G.edge x) ≠ 5

/-- Test the two pentagons at a node; the remaining face retains its exact
arity rather than being dropped from the quiz-tree index. -/
def quiz (qa : QArity) : Quiz :=
  quiz3 qa .qa5 .qa5 .ask0 .ask0 .ask0

def arities : List QArity := [.qa5, .qa6, .qa7, .qa8, .qa9, .qa10, .qa11]

/-- Add the seven arity-indexed readings without changing the retained tree. -/
def addQuizzes : List QArity → QuizTree → QuizTree
  | [], tree => tree
  | qa :: rest, tree => addQuizzes rest (QuizTree.storeQz (quiz qa) tree)

def addP2 (tree : QuizTree) : QuizTree := addQuizzes arities tree

/-- Every successful reading supplies actual adjacent pentagonal faces.
Planarity and a face-size restriction on the remaining face are unnecessary. -/
theorem quiz_adjacent {D : Type} [Finite D] {G : Hypermap D}
    (qa : QArity) {x : D} (fit : G.Fitqz x (quiz qa)) :
    ∃ u v, G.arity u = 5 ∧ G.arity v = 5 ∧ G.Adj u v := by
  rw [quiz, G.fitqz_quiz3] at fit
  refine ⟨G.qstepR x, G.edge x, fit.1.2.1.symm, fit.2.1.symm, ?_⟩
  exact G.adj_node (G.edge x)

/-- The edge-based law also excludes arbitrary adjacent face representatives. -/
theorem no_adjacent (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) {u v : D}
    (fu : G.arity u = 5) (fv : G.arity v = 5) (adj : G.Adj u v) : False := by
  obtain ⟨z, uz, zv⟩ := adj
  exact law G minimal z ((G.arity_cface uz).symm.trans fu)
    ((G.arity_cface zv).trans fv)

theorem no_quiz (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (qa : QArity) (x : D) :
    ¬ G.Fitqz x (quiz qa) := by
  intro fit
  obtain ⟨u, v, fu, fv, adj⟩ := quiz_adjacent qa fit
  exact no_adjacent law minimal fu fv adj

/-- A kernel-to-map preembedding preserves the two actual pentagons and their
common edge. This transports an entire family without using its individual
colouring-repair certificates. -/
theorem no_preembedded_pentagons (law : P2Law)
    {Dc Dm : Type} [Finite Dc] [Finite Dm]
    {Gc : Hypermap Dc} {Gm : Hypermap Dm} {ring : List Dc} {h : Dc → Dm}
    (embeddable : Gc.Embeddable ring) (minimal : Gm.MinimalCounterExample)
    (pre : Preembedding Gc Gm h {z | Gc.Kernel ring z})
    {x : Dc} (inner : Gc.Kernel ring x) (other : Gc.Kernel ring (Gc.edge x))
    (first : Gc.arity x = 5) (second : Gc.arity (Gc.edge x) = 5) : False := by
  apply law Gm minimal (h x) ((pre.arity x inner).trans first)
  rw [← embed_functor embeddable minimal.plain minimal.cubic pre inner other]
  exact (pre.arity _ other).trans second

/-- A classification witness refers to actual internal faces of the exact
configuration map, not to an unlabelled graph shape. -/
def KernelP2 (cf : Config) : Prop :=
  ∃ x : (cfmap cf).Dart,
    (cfmap cf).map.Kernel (cfring cf) x ∧
    (cfmap cf).map.Kernel (cfring cf) ((cfmap cf).map.edge x) ∧
    (cfmap cf).map.arity x = 5 ∧
    (cfmap cf).map.arity ((cfmap cf).map.edge x) = 5

/-- The same generic embedding argument excludes every configuration with a
certified internal P2, in either orientation. -/
theorem no_fit_kernelP2 (law : P2Law) {cf : Config} (pair : KernelP2 cf)
    (right : (cfquiz cf).IsQuizR)
    {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (x : D) : ¬ G.Fitqz x (cfquiz cf) := by
  intro fit
  obtain ⟨_, valid⟩ := valid_cfquiz right
  have embeddable := embeddable_cfquiz right
  have plain : (cfmap cf).map.Plain := embeddable.base.base.base.base.plain
  have cubic : (cfmap cf).map.Quasicubic (cfring cf) :=
    embeddable.base.base.base.base.quasicubic
  obtain ⟨u, inner, other, first, second⟩ := pair
  exact no_preembedded_pentagons law embeddable minimal
    (quiz_preembedding minimal.plain minimal.cubic plain cubic valid fit)
    inner other first second

/-- Recognition never introduces a new way to fit a minimal counterexample
when the adjacent-pentagon law and retained-tree exclusions are supplied. -/
theorem no_fit_addQuizzes (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (qas : List QArity) (tree : QuizTree)
    (excluded : ∀ y, ¬ G.Fit y tree) : ∀ y, ¬ G.Fit y (addQuizzes qas tree) := by
  induction qas generalizing tree with
  | nil => exact excluded
  | cons qa rest ih =>
    apply ih
    intro y fit
    rcases G.fit_storeQz minimal.plain minimal.cubic y (quiz qa) tree fit with h | h
    · obtain ⟨_, z, hz⟩ := h
      exact no_quiz law minimal qa z hz
    · exact excluded y h

theorem no_fit_addP2 (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (tree : QuizTree)
    (excluded : ∀ y, ¬ G.Fit y tree) : ∀ y, ¬ G.Fit y (addP2 tree) :=
  no_fit_addQuizzes law minimal arities tree excluded

/-- An individual retained repair excludes its quiz in an actual minimal map.
No soundness theorem for the complete catalogue is used. -/
theorem no_fit_reducible_quiz {cf : Config} (reducible : CfReducible cf)
    (right : (cfquiz cf).IsQuizR) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (x : D) : ¬ G.Fitqz x (cfquiz cf) := by
  intro fit
  obtain ⟨_, valid⟩ := valid_cfquiz right
  have embeddable := embeddable_cfquiz right
  have plain : (cfmap cf).map.Plain := embeddable.base.base.base.base.plain
  have cubic : (cfmap cf).map.Quasicubic (cfring cf) :=
    embeddable.base.base.base.base.quasicubic
  exact not_embed_reducible embeddable minimal
    (quiz_preembedding minimal.plain minimal.cubic plain cubic valid fit) reducible

/-- Soundness uses only the configurations explicitly retained in `configs`.
Membership in the full catalogue is not an assumption. -/
theorem no_fit_retained (configs : List Config)
    (reducible : ∀ cf ∈ configs, CfReducible cf)
    {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (x : D) :
    ¬ G.Fit x (cfquizTree configs) := by
  intro fit
  obtain ⟨cf, member, right, reading⟩ := G.fit_cfquizTree minimal.plain minimal.cubic
    x configs fit
  obtain ⟨_, valid⟩ := valid_cfquiz right
  have embeddable := embeddable_cfquiz right
  have plain : (cfmap cf).map.Plain := embeddable.base.base.base.base.plain
  have cubic : (cfmap cf).map.Quasicubic (cfring cf) :=
    embeddable.base.base.base.base.quasicubic
  rcases reading with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible embeddable minimal
      (quiz_preembedding minimal.plain minimal.cubic plain cubic valid hy)
      (reducible cf member)
  · exact not_embed_reducible embeddable minimal.mirror
      (quiz_preembedding minimal.mirror.plain minimal.mirror.cubic plain cubic valid hy)
      (reducible cf member)

def solver (configs : List Config) : Part → Bool :=
  redpart (addP2 (cfquizTree configs))

/-- The actual recursive checker accepts a part only if no minimal map fits it,
under the law and the individual certificates for the retained configurations. -/
theorem solver_sound (law : P2Law) (configs : List Config)
    (reducible : ∀ cf ∈ configs, CfReducible cf) : RedpartSound (solver configs) := by
  intro D _ G minimal x p checked
  exact G.no_fit_redpart minimal.plainCubicPentagonal
    (no_fit_addP2 law minimal _ (no_fit_retained configs reducible minimal)) checked x

/-- A checker success discharges a real presentation branch. This consumes the
same fitted occurrence, including all its original geometric observations. -/
theorem succeed (law : P2Law) (configs : List Config)
    (reducible : ∀ cf ∈ configs, CfReducible cf) {p₀ p : Part}
    (checked : solver configs p = true) : SucceedsIn p₀ p :=
  succeed_by_reducibility (solver_sound law configs reducible) checked

theorem source5_checked :
    checkDbound1 (solver []) (druleFork Part.conversePart 5) (Part.free 5) 5 = true := by
  decide +kernel

theorem source6_checked :
    checkDbound1 (solver []) (druleFork Part.conversePart 6) (Part.free 6) 5 = true := by
  decide +kernel

theorem source7_checked :
    checkDbound1 (solver []) (druleFork Part.conversePart 7) (Part.free 7) 5 = true := by
  decide +kernel

theorem source8_checked :
    checkDbound1 (solver []) (druleFork Part.conversePart 8) (Part.free 8) 5 = true := by
  decide +kernel

/-- The positive-hub arity cap needs only P2, without a retained configuration.
This is the reference's source-charge argument with its checker parameter
changed explicitly and all four finite checks replayed. -/
theorem dscore1_le_five (law : P2Law) {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (y : D) : G.dscore1 y ≤ 5 := by
  have sound : RedpartSound (solver []) := solver_sound law [] (by simp)
  have excluded : ∀ (z : D) (q : Part), solver [] q = true → ¬ G.ExactFitp z q :=
    fun z q checked => sound G minimal z q checked
  set x := G.invFace2 y with hx
  have hy : y = G.face (G.face x) := (G.face_face_invFace2 y).symm
  rw [hy, G.dbound1_eq (show G.arity x = G.arity x from rfl)]
  by_cases hrange : 5 ≤ G.arity x ∧ G.arity x ≤ 8
  · have fit : G.ExactFitp x (Part.free (G.arity x)) :=
      G.exact_fitp_free minimal.pentagonal x
    rw [← (druleFork Part.conversePart (G.arity x)).source_eq]
    refine G.checkDbound1_le excluded fit ?_
    obtain ⟨lower, upper⟩ := hrange
    interval_cases h : G.arity x
    · exact source5_checked
    · exact source6_checked
    · exact source7_checked
    · exact source8_checked
  · rw [pickSourceDrules_eq_nil hrange, dbound1]
    simp

/-- The remaining coverage obligation is exactly the seven arity
presentations for this changed checker. No original presentation theorem is
silently transferred to a checker with different recognition semantics. -/
theorem no_minimalCounterExample_of_checks (law : P2Law) (configs : List Config)
    (reducible : ∀ cf ∈ configs, CfReducible cf)
    (presentations : ∀ n, 5 ≤ n → n ≤ 11 →
      ExcludedArity (RedpartSound (solver configs)) n)
    {D : Type} [Finite D] (G : Hypermap D) : ¬ G.MinimalCounterExample := by
  intro minimal
  have geometry : G.PlanarPlainCubicConnected :=
    ⟨⟨⟨minimal.plain, minimal.cubic⟩, minimal.connected⟩, minimal.planar⟩
  obtain ⟨x, positive⟩ := G.posz_dscore geometry
  have lower : 5 ≤ G.arity x := minimal.pentagonal x
  have upper : G.arity x < 12 :=
    G.dscore_cap1 (dscore1_le_five law minimal) positive (by norm_num)
  exact presentations (G.arity x) lower (by omega)
    (solver_sound law configs reducible) G x
    ⟨minimal, minimal.pentagonal, positive⟩ rfl

/-- Generic real-plane assembly. The selected configuration list and all
seven changed-checker presentations remain explicit; their smallness and
finite certification are separate obligations. -/
theorem fourColorTheorem_of_checks (law : P2Law) (configs : List Config)
    (reducible : ∀ cf ∈ configs, CfReducible cf)
    (presentations : ∀ n, 5 ≤ n → n ≤ 11 →
      ExcludedArity (RedpartSound (solver configs)) n) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability
    (no_minimalCounterExample_of_checks law configs reducible presentations)

end FourColor.P2Conditional
