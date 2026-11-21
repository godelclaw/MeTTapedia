import FourColor.Color
import Mathlib.Tactic

/-!
# Exact failed-colouring witnesses on arbitrarily branching trees

Every nonroot tree vertex has one more available colour than children.
Hence each rooted branch has a complete colouring. If its root colour
is forced, the child root colours are forced too, and together with the
outside observations they exhaust the three colours different from the
common rigid colour. A failed three-branch junction therefore supplies
one complete, compatible field of forced edge colours.

The argument is uniform in tree size and branching. It records the shared
colour witnesses; it does not replace them by independent possibilities.
-/
namespace FourColor.TreeBoundaryRepair

open Color
noncomputable section

inductive Shape
  | leaf
  | step (child : Shape)
  | fork (left right : Shape)
  deriving DecidableEq

def Vertex : Shape → Type
  | .leaf => Unit
  | .step t => Option (Vertex t)
  | .fork l r => Option (Vertex l ⊕ Vertex r)

def root : (t : Shape) → Vertex t
  | .leaf => ()
  | .step _ | .fork _ _ => none

universe u

def Observation (X : Type u) : Shape → Type u
  | .leaf => X × X
  | .step t => X × Observation X t
  | .fork l r => Observation X l × Observation X r

def Valid (hub : Color) : (t : Shape) → Observation Color t → (Vertex t → Color) → Prop
  | .leaf, obs, f => f () ≠ hub ∧ f () ≠ obs.1 ∧ f () ≠ obs.2
  | .step t, obs, f => f none ≠ hub ∧ f none ≠ obs.1 ∧
      f none ≠ f (some (root t)) ∧ Valid hub t obs.2 (fun v => f (some v))
  | .fork l r, obs, f => f none ≠ hub ∧
      f none ≠ f (some (.inl (root l))) ∧ f none ≠ f (some (.inr (root r))) ∧
      Valid hub l obs.1 (fun v => f (some (.inl v))) ∧
      Valid hub r obs.2 (fun v => f (some (.inr v)))

def Apart (hub a b c : Color) : Prop :=
  a ≠ hub ∧ b ≠ hub ∧ c ≠ hub ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  by decide +kernel

private theorem rigid_palette : ∀ h p q c : Color,
    (∀ a : Color, a ≠ h → a ≠ p → a ≠ q → a = c) → Apart h c p q := by
  unfold Apart
  decide +kernel

private theorem full_palette : ∀ h a b c : Color,
    (¬ ∃ d : Color, d ≠ h ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) → Apart h a b c := by
  unfold Apart
  decide +kernel

def stepField {t : Shape} (c : Color) (f : Vertex t → Color) : Vertex (.step t) → Color :=
  fun v => Option.elim v c f

def forkField {l r : Shape} (c : Color) (f : Vertex l → Color) (g : Vertex r → Color) :
    Vertex (.fork l r) → Color := fun v => Option.elim v c (Sum.elim f g)

theorem exists_valid (hub : Color) : ∀ (t : Shape) (obs : Observation Color t),
    ∃ f : Vertex t → Color, Valid hub t obs f := by
  intro t
  induction t with
  | leaf =>
    intro obs
    obtain ⟨c,ch,cp,cq⟩ := fourth hub obs.1 obs.2
    exact ⟨fun _ => c,ch,cp,cq⟩
  | step t ih =>
    intro obs
    obtain ⟨f,valid⟩ := ih obs.2
    obtain ⟨c,ch,cp,cd⟩ := fourth hub obs.1 (f (root t))
    exact ⟨stepField c f,ch,cp,cd,valid⟩
  | fork l r il ir =>
    intro obs
    obtain ⟨f,vf⟩ := il obs.1
    obtain ⟨g,vg⟩ := ir obs.2
    obtain ⟨c,ch,cd,ce⟩ := fourth hub (f (root l)) (g (root r))
    exact ⟨forkField c f g,ch,cd,ce,vf,vg⟩

def Critical (hub : Color) : (t : Shape) → Observation Color t → Color → Prop
  | .leaf, obs, c => Apart hub c obs.1 obs.2
  | .step t, obs, c => ∃ d, Critical hub t obs.2 d ∧ Apart hub c d obs.1
  | .fork l r, obs, c => ∃ d e, Critical hub l obs.1 d ∧
      Critical hub r obs.2 e ∧ Apart hub c d e

theorem forced_critical (hub : Color) : ∀ (t : Shape) (obs : Observation Color t) (c : Color),
    (∀ f : Vertex t → Color, Valid hub t obs f → f (root t) = c) →
      Critical hub t obs c := by
  intro t
  induction t with
  | leaf =>
    intro obs c forced
    exact rigid_palette hub obs.1 obs.2 c (fun a ha hp hq => forced (fun _ => a) ⟨ha,hp,hq⟩)
  | step t ih =>
    intro obs c forced
    obtain ⟨f,valid⟩ := exists_valid hub t obs.2
    let d := f (root t)
    have apart := rigid_palette hub obs.1 d c
      (fun a ha hp hd => forced (stepField a f) ⟨ha,hp,hd,valid⟩)
    have child_forced (g : Vertex t → Color) (vg : Valid hub t obs.2 g) : g (root t) = d := by
      by_contra different
      have equal := forced (stepField d g) ⟨apart.2.2.1,apart.2.2.2.2.2.symm,
        (Ne.symm different),vg⟩
      exact apart.2.2.2.2.1 equal.symm
    refine ⟨d,ih obs.2 d child_forced,?_⟩
    dsimp only [Apart] at apart ⊢
    tauto
  | fork l r il ir =>
    intro obs c forced
    obtain ⟨f,vf⟩ := exists_valid hub l obs.1
    obtain ⟨g,vg⟩ := exists_valid hub r obs.2
    let d := f (root l)
    let e := g (root r)
    have apart := rigid_palette hub d e c
      (fun a ha hd he => forced (forkField a f g) ⟨ha,hd,he,vf,vg⟩)
    have left_forced (f' : Vertex l → Color) (vf' : Valid hub l obs.1 f') : f' (root l) = d := by
      by_contra different
      have equal := forced (forkField d f' g) ⟨apart.2.1,(Ne.symm different),
        apart.2.2.2.2.2,vf',vg⟩
      exact apart.2.2.2.1 equal.symm
    have right_forced (g' : Vertex r → Color) (vg' : Valid hub r obs.2 g') : g' (root r) = e := by
      by_contra different
      have equal := forced (forkField e f g') ⟨apart.2.2.1,
        apart.2.2.2.2.2.symm,(Ne.symm different),vf,vg'⟩
      exact apart.2.2.2.2.1 equal.symm
    exact ⟨d,e,il obs.1 d left_forced,ir obs.2 e right_forced,apart⟩

def JunctionValid (hub c : Color) {l m r : Shape}
    (lo : Observation Color l) (mo : Observation Color m) (ro : Observation Color r)
    (f : Vertex l → Color) (g : Vertex m → Color) (k : Vertex r → Color) : Prop :=
  c ≠ hub ∧ Valid hub l lo f ∧ Valid hub m mo g ∧ Valid hub r ro k ∧
    c ≠ f (root l) ∧ c ≠ g (root m) ∧ c ≠ k (root r)

theorem junction_critical (hub : Color) {l m r : Shape}
    (lo : Observation Color l) (mo : Observation Color m) (ro : Observation Color r)
    (blocked : ¬ ∃ c f g k, JunctionValid hub c lo mo ro f g k) :
    ∃ a b c, Critical hub l lo a ∧ Critical hub m mo b ∧ Critical hub r ro c ∧
      Apart hub a b c := by
  obtain ⟨f,vf⟩ := exists_valid hub l lo
  obtain ⟨g,vg⟩ := exists_valid hub m mo
  obtain ⟨k,vk⟩ := exists_valid hub r ro
  let a := f (root l)
  let b := g (root m)
  let c := k (root r)
  have apart : Apart hub a b c := full_palette hub a b c (by
    rintro ⟨d,dh,da,db,dc⟩
    exact blocked ⟨d,f,g,k,dh,vf,vg,vk,da,db,dc⟩)
  have left_forced (f' : Vertex l → Color) (vf' : Valid hub l lo f') : f' (root l) = a := by
    by_contra different
    exact blocked ⟨a,f',g,k,apart.1,vf',vg,vk,(Ne.symm different),
      apart.2.2.2.1,apart.2.2.2.2.1⟩
  have middle_forced (g' : Vertex m → Color) (vg' : Valid hub m mo g') : g' (root m) = b := by
    by_contra different
    exact blocked ⟨b,f,g',k,apart.2.1,vf,vg',vk,apart.2.2.2.1.symm,
      (Ne.symm different),apart.2.2.2.2.2⟩
  have right_forced (k' : Vertex r → Color) (vk' : Valid hub r ro k') : k' (root r) = c := by
    by_contra different
    exact blocked ⟨c,f,g,k',apart.2.2.1,vf,vg,vk',apart.2.2.2.2.1.symm,
      apart.2.2.2.2.2.symm,(Ne.symm different)⟩
  exact ⟨a,b,c,forced_critical hub l lo a left_forced,
    forced_critical hub m mo b middle_forced,forced_critical hub r ro c right_forced,apart⟩

theorem junction_repair (hub : Color) {l m r : Shape}
    (lo : Observation Color l) (mo : Observation Color m) (ro : Observation Color r)
    (noCritical : ¬ ∃ a b c, Critical hub l lo a ∧ Critical hub m mo b ∧
      Critical hub r ro c ∧ Apart hub a b c) :
    ∃ c f g k, JunctionValid hub c lo mo ro f g k := by
  by_contra blocked
  exact noCritical (junction_critical hub lo mo ro blocked)

end
end FourColor.TreeBoundaryRepair
