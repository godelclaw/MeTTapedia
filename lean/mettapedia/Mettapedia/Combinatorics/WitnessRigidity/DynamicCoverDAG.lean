import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverTransfer

/-!
# Decomposable circuits with shared gates

The gate type indexes a DAG. Its height decreases along every wire.
A scope lists variables read by a gate. Leaves can be arbitrary local
predicates. An accepting choice can pass to any accepting alternative
that implies it, and conjunctions must have disjoint input scopes.
There is no bound on fan-out or on the number of accepting alternatives.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset

variable {I G : Type*}

def Reads (s : Finset I) (p : (I → Bool) → Prop) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → p x → p y

/-- Semantic gate rules. The choice rule permits any collection of
lower gates of smaller or equal scope whose union is the given gate. -/
inductive Rule (scope : G → Finset I) (yes : G → (I → Bool) → Prop)
    (level : G → ℕ) (limit : ℕ) (g : G) : Prop
  | leaf (size : (scope g).card ≤ limit) (locality : Reads (scope g) (yes g))
  | choice (child : ∀ x, yes g x →
      ∃ h, level h < level g ∧ scope h ⊆ scope g ∧ yes h x ∧ ∀ z, yes h z → yes g z)
  | both (h k : G) (lh : level h < level g) (lk : level k < level g)
      (disj : Disjoint (scope h) (scope k))
      (whole : ∀ i, i ∈ scope g ↔ i ∈ scope h ∨ i ∈ scope k)
      (test : ∀ x, yes g x ↔ yes h x ∧ yes k x)

structure DAG (I G : Type*) (limit : ℕ) where
  scope : G → Finset I
  yes : G → (I → Bool) → Prop
  level : G → ℕ
  rules : ∀ g, Rule scope yes level limit g

namespace DAG
variable {limit : ℕ} (C : DAG I G limit)

theorem reads (g : G) : Reads (C.scope g) (C.yes g) := by
  induction g using WellFounded.induction (measure C.level).wf with
  | h g ih =>
    cases C.rules g with
    | leaf _ h => exact h
    | choice choose =>
      intro x y agree ok
      obtain ⟨h, lt, sub, good, pass⟩ := choose x ok
      exact pass y (ih h lt x y (fun i hi => agree i (sub hi)) good)
    | both h k lh lk _ whole test =>
      intro x y agree ok
      obtain ⟨a, b⟩ := (test x).mp ok
      exact (test y).mpr
        ⟨ih h lh _ _ (fun i hi => agree i ((whole i).mpr (.inl hi))) a,
         ih k lk _ _ (fun i hi => agree i ((whole i).mpr (.inr hi))) b⟩

variable [DecidableEq I] {F : (I → Bool) → Prop} {g h k : G} {x : I → Bool}

def mask (g : G) : I → Bool := fun i => decide (i ∈ C.scope g)

/-- A live gate can supply any of its accepting assignments to this
particular outer context. The same gate can serve many contexts. -/
def Live (F : (I → Bool) → Prop) (g : G) (x : I → Bool) :=
  C.yes g x ∧ ∀ z, C.yes g z → F (splice (C.mask g) z x)

theorem live_recombines (F : (I → Bool) → Prop) (g : G) :
    Recombines F (C.mask g) (C.Live F g) :=
  fun a _ ha hb => hb.2 a ha.1

theorem live_root (ok : C.yes g = F) (sat : F x) : C.Live F g x := by
  refine ⟨ok.symm ▸ sat, fun z hz => ?_⟩
  rw [← ok]
  exact C.reads g _ _ (fun i hi => by simp [splice, mask, hi]) hz

omit [DecidableEq I] in
theorem nested {s t : I → Bool} (sub : ∀ i, s i = true → t i = true)
    (z x : I → Bool) : splice t (splice s z x) x = splice s z x := by
  funext i
  cases hs : s i with
  | false => simp [splice, hs]
  | true => simp [splice, hs, sub i hs]

theorem descend (live : C.Live F g x)
    (sub : C.scope h ⊆ C.scope g) (yes : C.yes h x)
    (pass : ∀ z, C.yes h z → C.yes g (splice (C.mask h) z x)) :
    C.Live F h x := by
  refine ⟨yes, fun z hz => ?_⟩
  have e := live.2 _ (pass z hz)
  have imp : ∀ i, C.mask h i = true → C.mask g i = true := by
    simpa [mask] using (show ∀ i, i ∈ C.scope h → i ∈ C.scope g from fun _ hi => sub hi)
  rwa [nested imp] at e

theorem descend_choice (live : C.Live F g x) (sub : C.scope h ⊆ C.scope g)
    (yes : C.yes h x) (pass : ∀ z, C.yes h z → C.yes g z) :
    C.Live F h x :=
  C.descend live sub yes fun z hz =>
    pass _ (C.reads h z _ (fun i hi => by simp [splice, mask, hi]) hz)

theorem descend_both (live : C.Live F g x)
    (sub : C.scope h ⊆ C.scope g) (disj : Disjoint (C.scope h) (C.scope k))
    (test : ∀ y, C.yes g y ↔ C.yes h y ∧ C.yes k y) :
    C.Live F h x := by
  obtain ⟨a,b⟩ := (test x).mp live.1
  apply C.descend live sub a
  intro z hz
  refine (test _).mpr ⟨C.reads h z _ (fun i hi => by simp [splice, mask, hi]) hz, ?_⟩
  exact C.reads k _ _ (fun i hi => by
    have ne := Finset.disjoint_left.mp disj.symm hi
    simp [splice, mask, ne]) b

end DAG
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
