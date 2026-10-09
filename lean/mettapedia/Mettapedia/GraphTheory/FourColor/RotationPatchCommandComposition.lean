import Mettapedia.GraphTheory.FourColor.StoppedRowCommandCheck

/-! # Exact composition of shared commands using one colour pair

Consecutive commands using the same transposition merge by exclusive-or
of their retained vertex choices. The last actual edge field is retained,
so this removes stages without weakening joint endpoint agreement or the
physical interpretation. This does not supply a useful repair history.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationPatchCommandComposition

open RotationPatchCommands RotationPatchKempe StoppedRowCommandCheck
open CubicRotationByteCertificate GoertzelV24HexagonPairingTargetAwareBoundary

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem swap_twice (pair : TaitColorPair) (c : Color) :
    Color.swap pair.colors.1 pair.colors.2
      (Color.swap pair.colors.1 pair.colors.2 c) = c :=
  Equiv.swap_apply_self _ _ _

/-- The same final field supplies the joint agreement for the merged command. -/
theorem merge_admitted (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)
    (before middle after : E → Color) (pair : TaitColorPair)
    (first second : V → Bool)
    (hfirst : Admitted RS keep before middle pair first)
    (hsecond : Admitted RS keep middle after pair second) :
    Admitted RS keep before after pair (fun v => Bool.xor (first v) (second v)) := by
  intro d hd
  rw [hsecond d hd, hfirst d hd]
  cases h1 : first (RS.vertOf d) <;> cases h2 : second (RS.vertOf d) <;>
    simp [h1, h2, swap_twice]

/-- Choices for any finite same-pair run compose without a new colouring. -/
def xorSelection : List (V → Bool) → V → Bool
  | [] => fun _ => false
  | choice :: rest => fun v => Bool.xor (choice v) (xorSelection rest v)

/-- Every intermediate field is shared by the two neighbouring stages. -/
def SamePairRun (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)
    (pair : TaitColorPair) : List (V → Bool) → (E → Color) → (E → Color) → Prop
  | [], before, after => before = after
  | choice :: rest, before, after =>
      ∃ middle, Admitted RS keep before middle pair choice ∧
        SamePairRun RS keep pair rest middle after

/-- Arbitrarily many consecutive same-pair stages reduce to one exact command. -/
theorem run_admitted (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)
    (pair : TaitColorPair) (choices : List (V → Bool))
    (before after : E → Color) (run : SamePairRun RS keep pair choices before after) :
    Admitted RS keep before after pair (xorSelection choices) := by
  induction choices generalizing before after with
  | nil =>
    change before = after at run
    subst after
    intro d hd
    rfl
  | cons choice rest ih =>
    obtain ⟨middle, first, following⟩ := run
    exact merge_admitted RS keep before middle after pair choice
      (xorSelection rest) first (ih middle after following)

/-- Reconstruction conditions on the last field survive normalization literally. -/
theorem run_proper (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)
    (pair : TaitColorPair) (choices : List (V → Bool))
    (before after : E → Color) (run : SamePairRun RS keep pair choices before after)
    (proper : LocalProper RS keep before) : LocalProper RS keep after :=
  admitted_proper RS keep before after pair (xorSelection choices)
    (run_admitted RS keep pair choices before after run) proper

/-- The merged command is an actual saturated region on a decoded source map. -/
theorem run_physical {n m : Nat} [NeZero n] [NeZero m]
    (code : Code n m) (valid : code.Valid) (keep : Fin n → Prop)
    (pair : TaitColorPair) (choices : List (Fin n → Bool))
    (before after : Fin m → Color)
    (run : SamePairRun (code.rotation valid) keep pair choices before after) :
    PhysicalStage code valid keep before after pair :=
  stage_physical code valid keep before after pair (xorSelection choices)
    (run_admitted (code.rotation valid) keep pair choices before after run)

abbrev Command (V : Type u) := TaitColorPair × (V → Bool)

/-- A finite command history retains its actual intermediate edge fields. -/
def Run (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop) :
    List (Command V) → (E → Color) → (E → Color) → Prop
  | [], before, after => before = after
  | command :: rest, before, after =>
      ∃ middle, Admitted RS keep before middle command.1 command.2 ∧
        Run RS keep rest middle after

/-- Merge adjacent equal colour pairs, retaining the order of other stages. -/
def normalize : List (Command V) → List (Command V)
  | [] => []
  | command :: rest =>
      match normalize rest with
      | [] => [command]
      | next :: following =>
          if command.1 = next.1 then
            (command.1, fun v => Bool.xor (command.2 v) (next.2 v)) :: following
          else command :: next :: following

def Alternating : List (Command V) → Prop
  | [] => True
  | [_] => True
  | command :: next :: rest => command.1 ≠ next.1 ∧ Alternating (next :: rest)

/-- Normalization omits no physically admitted history or final repair field. -/
theorem normalize_run (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)
    (commands : List (Command V)) (before after : E → Color)
    (run : Run RS keep commands before after) :
    Run RS keep (normalize commands) before after := by
  induction commands generalizing before after with
  | nil => exact run
  | cons command rest ih =>
    obtain ⟨middle, first, remaining⟩ := run
    have following := ih middle after remaining
    cases hn : normalize rest with
    | nil =>
      simpa only [normalize, hn] using
        (show Run RS keep (command :: normalize rest) before after from
          ⟨middle, first, following⟩)
    | cons next tail =>
      rw [hn] at following
      by_cases hp : command.1 = next.1
      · obtain ⟨later, second, remaining⟩ := following
        rw [← hp] at second
        have merged := merge_admitted RS keep before middle later command.1
          command.2 next.2 first second
        simpa only [normalize, hn, ite_eq_left hp] using
          (show Run RS keep
            ((command.1, fun v => Bool.xor (command.2 v) (next.2 v)) :: tail)
            before after from ⟨later, merged, remaining⟩)
      · simpa only [normalize, hn, ite_eq_right hp] using
          (show Run RS keep (command :: next :: tail) before after from
            ⟨middle, first, following⟩)

omit [Fintype V] [DecidableEq V] in
theorem normalize_alternating (commands : List (Command V)) :
    Alternating (normalize commands) := by
  induction commands with
  | nil => trivial
  | cons command rest ih =>
    cases hn : normalize rest with
    | nil => simp [normalize, hn, Alternating]
    | cons next tail =>
      rw [hn] at ih
      by_cases hp : command.1 = next.1
      · cases tail with
        | nil => simp [normalize, hn, hp, Alternating]
        | cons later following =>
          simpa [normalize, hn, hp, Alternating] using ih
      · simpa only [normalize, hn, ite_eq_right hp, Alternating] using
          (show command.1 ≠ next.1 ∧ Alternating (next :: tail) from ⟨hp, ih⟩)

omit [Fintype V] [DecidableEq V] in
theorem normalize_length (commands : List (Command V)) :
    (normalize commands).length ≤ commands.length := by
  induction commands with
  | nil => rfl
  | cons command rest ih =>
    cases hn : normalize rest with
    | nil => simp [normalize, hn]
    | cons next tail =>
      rw [hn] at ih
      simp only [normalize, hn]
      split <;> simp only [List.length_cons] at * <;> omega

/-- The original reconstruction predicate sees exactly the same final witness. -/
theorem normalized_repair (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)
    (commands : List (Command V)) (before after : E → Color)
    (repair : (E → Color) → Prop)
    (run : Run RS keep commands before after) (success : repair after) :
    Run RS keep (normalize commands) before after ∧
      Alternating (normalize commands) ∧
      (normalize commands).length ≤ commands.length ∧ repair after :=
  ⟨normalize_run RS keep commands before after run,
    normalize_alternating commands, normalize_length commands, success⟩

end Mettapedia.GraphTheory.FourColor.RotationPatchCommandComposition
