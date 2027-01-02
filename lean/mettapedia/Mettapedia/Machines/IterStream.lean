module

public import Mettapedia.Machines.IterRevision

/-!
# An exact finite view of an open Iter batch

Before the end of a retained stream each new input supplies one name.
The end supplies the clock flag. A saved decision has no successors.
An observer can see the final decision but cannot inspect the prefix.
The concrete graph has one reading state per finite prefix. The
quotient has two reading states and three different saved decisions.

This is the input protocol for the batch decision, not a model of tool
side effects. IterRevision.length_visible treats the different problem
of a pending list whose calls have already been selected.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.IterController.Stream

inductive Saved where
  | more | limit | fresh
  deriving DecidableEq

def Saved.answer : Saved → Answer
  | .more => .boundary false false false
  | .limit => .boundary true false true
  | .fresh => .boundary true true true

def save (seen full : Bool) : Saved :=
  if seen then .fresh else if full then .limit else .more

theorem finish (seen full : Bool) :
    (save seen full).answer = (Revision.upstream full).finish seen := by
  cases seen <;> cases full <;> rfl

inductive Point (A : Type) where
  | reading (state : A)
  | saved (result : Saved)
  deriving DecidableEq

abbrev Prefix := Point (List Bool)
abbrev View := Point Bool

def seen (xs : List Bool) : Bool := xs.foldl (· || ·) false

def project : Prefix → View
  | .reading xs => .reading (seen xs)
  | .saved d => .saved d

theorem projected_answer (xs : List Bool) (full : Bool) :
    (save (seen xs) full).answer = Revision.run (Revision.upstream full) false xs := by
  rw [finish]
  rfl

/-- Each case has two input choices. A name keeps the stream open,
whereas an end marker saves the decision. -/
inductive Move {A : Type} (add : A → Bool → A) (flag : A → Bool) :
    Point A → Point A → Prop where
  | name (s : A) (nop : Bool) : Move add flag (.reading s) (.reading (add s nop))
  | close (s : A) (full : Bool) : Move add flag (.reading s) (.saved (save (flag s) full))

abbrev Append := Move (fun (xs : List Bool) b => xs ++ [b]) seen
abbrev Next := Move (· || ·) id

theorem seen_append (xs : List Bool) (b : Bool) : seen (xs ++ [b]) = (seen xs || b) := by
  simp [seen, List.foldl_append]

theorem forward {x y : Prefix} (h : Append x y) : Next (project x) (project y) := by
  cases h with
  | name xs b =>
    simp only [project, seen_append]
    exact .name (seen xs) b
  | close xs b => exact .close (seen xs) b

theorem backward {x : Prefix} {v : View} (h : Next (project x) v) :
    ∃ y, Append x y ∧ project y = v := by
  cases x with
  | saved d => cases h
  | reading xs =>
    simp only [project] at h
    cases h with
    | name s b => exact ⟨_, .name xs b, by simp only [project, seen_append]⟩
    | close s b => exact ⟨_, .close xs b, rfl⟩

theorem diamond_iff (p : View → Prop) (x : Prefix) :
    (∃ y, Append x y ∧ p (project y)) ↔ ∃ z, Next (project x) z ∧ p z := by
  constructor
  · rintro ⟨y,h,hy⟩
    exact ⟨_, forward h, hy⟩
  · rintro ⟨z,h,hz⟩
    obtain ⟨y,step,rfl⟩ := backward h
    exact ⟨y,step,hz⟩

theorem box_iff (p : View → Prop) (x : Prefix) :
    (∀ y, Append x y → p (project y)) ↔ ∀ z, Next (project x) z → p z := by
  constructor
  · intro h z step
    obtain ⟨y,xy,rfl⟩ := backward step
    exact h y xy
  · exact fun h y xy => h _ (forward xy)

variable {A : Type}

/-- Greatest fixed point of p and forward box. -/
def Safe (r : A → A → Prop) (p : A → Prop) (x : A) : Prop :=
  ∃ inv : A → Prop, inv x ∧ ∀ u, inv u → p u ∧ ∀ v, r u v → inv v

/-- Least fixed point of p or diamond. -/
inductive May (r : A → A → Prop) (p : A → Prop) : A → Prop where
  | now {x} (ok : p x) : May r p x
  | later {x y} (step : r x y) (next : May r p y) : May r p x

/-- Least fixed point of p or (a step exists and every successor
continues the proof). A dead end outside p fails this test. -/
inductive Must (r : A → A → Prop) (p : A → Prop) : A → Prop where
  | now {x} (ok : p x) : Must r p x
  | later {x} (enabled : ∃ y, r x y)
      (next : ∀ y, r x y → Must r p y) : Must r p x

theorem safe_iff (p : View → Prop) (x : Prefix) :
    Safe Append (p ∘ project) x ↔ Safe Next p (project x) := by
  constructor
  · rintro ⟨inv,hx,closed⟩
    refine ⟨fun v => ∃ a, inv a ∧ project a = v, ⟨_, hx, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(closed a ha).1, ?_⟩
    intro w step
    obtain ⟨b, ab, rfl⟩ := backward step
    exact ⟨b, (closed a ha).2 _ ab, rfl⟩
  · rintro ⟨inv,hx,closed⟩
    exact ⟨inv ∘ project, hx, fun a ha =>
      ⟨(closed _ ha).1, fun _ step => (closed _ ha).2 _ (forward step)⟩⟩

theorem may_iff (p : View → Prop) (x : Prefix) :
    May Append (p ∘ project) x ↔ May Next p (project x) := by
  constructor
  · intro h
    induction h with
    | now ok => exact .now ok
    | later step _ ih => exact .later (forward step) ih
  · intro h
    generalize eq : project x = z at h
    induction h generalizing x with
    | now ok => exact .now (show p (project x) from eq.symm ▸ ok)
    | later step _ ih =>
      subst_vars
      obtain ⟨b, ab, same⟩ := backward step
      exact .later ab (ih _ same)

theorem must_iff (p : View → Prop) (x : Prefix) :
    Must Append (p ∘ project) x ↔ Must Next p (project x) := by
  constructor
  · intro h
    induction h with
    | now ok => exact .now ok
    | later enabled _ ih =>
      obtain ⟨y, step⟩ := enabled
      refine .later ⟨_, forward step⟩ ?_
      intro z hz
      obtain ⟨a, ha, rfl⟩ := backward hz
      exact ih a ha
  · intro h
    generalize eq : project x = z at h
    induction h generalizing x with
    | now ok => exact .now (show p (project x) from eq.symm ▸ ok)
    | later enabled _ ih =>
      subst_vars
      obtain ⟨_, step⟩ := enabled
      obtain ⟨y, xy, _⟩ := backward step
      exact .later ⟨_, xy⟩ (fun a ha => ih _ (forward ha) _ rfl)

/-- Every saved answer must mark a fresh burst. Reading states
make no assertion about whether or when the stream will end. -/
def freshOnly : View → Prop
  | .reading _ => True
  | .saved d => d = .fresh

def finished : View → Prop
  | .reading _ => False
  | .saved _ => True

theorem always_fresh_iff (xs : List Bool) :
    Safe Append (freshOnly ∘ project) (.reading xs) ↔ seen xs = true := by
  rw [safe_iff]
  change Safe Next freshOnly (.reading (seen xs)) ↔ _
  constructor
  · rintro ⟨inv,h,closed⟩
    have result := (closed _ ((closed _ h).2 _ (.close (seen xs) false))).1
    cases e : seen xs <;> simp [e, freshOnly, save] at result ⊢
  · intro h
    let invariant : View → Prop
      | .reading b => b = true
      | .saved d => d = .fresh
    refine ⟨invariant, h, ?_⟩
    intro u hu
    constructor
    · cases u with
      | reading => exact True.intro
      | saved => exact hu
    · intro v step
      cases step with
      | name b c =>
        simp [invariant] at hu
        simp [invariant, hu]
      | close b f =>
        simp [invariant] at hu
        simp [invariant, hu, save]

/-- The immediate observation is either a saved result or a pending batch. -/
def observation {X : Type} : Point X → Option Saved
  | .reading _ => none
  | .saved d => some d

theorem observation_project (x : Prefix) : observation (project x) = observation x := by
  cases x <;> rfl

def representative : View → Prefix
  | .reading b => .reading (if b then [true] else [])
  | .saved d => .saved d

theorem project_representative (v : View) : project (representative v) = v := by
  cases v with
  | reading b => cases b <;> rfl
  | saved _ => rfl

/-- Any encoding that can recover the current result and decide just
this one safety property needs all five of the displayed states. -/
theorem minimal {S : Type} (encode : Prefix → S)
    (read : S → Option Saved) (safe : S → Prop)
    (current : ∀ x, read (encode x) = observation x)
    (correct : ∀ x, safe (encode x) ↔ Safe Append (freshOnly ∘ project) x) :
    Function.Injective (encode ∘ representative) := by
  intro u v eq
  have now := congrArg read eq
  simp only [Function.comp_apply, current] at now
  cases u <;> cases v <;> simp [representative, observation] at now ⊢
  · have future := congrArg safe eq
    simp only [Function.comp_apply, eq_iff_iff, correct] at future
    rename_i a b
    cases a <;> cases b <;> simp [representative, always_fresh_iff, seen] at future ⊢
  · exact now

theorem fresh_reachable (xs : List Bool) :
    May Append ((fun v => v = .saved .fresh) ∘ project) (.reading xs) := by
  rw [may_iff]
  apply May.later (.name (seen xs) true)
  apply May.later (.close _ false)
  exact May.now (by simp [save])

theorem not_must_of_loop {r : A → A → Prop} {p : A → Prop} {x : A}
    (loop : r x x) (miss : ¬p x) : ¬ Must r p x := by
  intro h
  induction h with
  | now ok => exact miss ok
  | later _ _ ih => exact ih _ loop loop miss

/-- An unlimited source can supply ordinary calls forever. A bound on
the actual retained list or a promise to end rules this execution out. -/
theorem no_forced_end (xs : List Bool) :
    ¬ Must Append (finished ∘ project) (.reading xs) := by
  rw [must_iff]
  apply not_must_of_loop
  · change Next (.reading (seen xs)) (.reading (seen xs))
    simpa using (Move.name (add := fun a b => a || b) (flag := id) (seen xs) false)
  · exact id

end Mettapedia.Machines.IterController.Stream
