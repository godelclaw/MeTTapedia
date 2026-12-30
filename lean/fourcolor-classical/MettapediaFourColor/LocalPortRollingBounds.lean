import MettapediaFourColor.LocalPortRollingExtension

/-!
# Moving one bound through overlapping regions

A bound records candidates that could arise if the chosen exterior
class failed to fill. Every partial fill towards the previous window
must respect its bound. For the next window take the image of all
remaining possibilities, then close again under exchanges.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G H : SimpleGraph W} {P : (W → Ink) → Prop}
  {k d j b : ℕ} [NeZero k] [NeZero j]
  {E : Patch k d} {X Y : Set (View j)}

structure Window (W : Type) (k : ℕ) where
  graph : SimpleGraph W
  rim : Fin k → W

def Window.seen (A : Window W k) (P : (W → Ink) → Prop) := actual A.graph A.rim P

structure Located (H G : SimpleGraph W) (E : Patch k d) (A : Window W k) : Prop where
  shared : H ≤ A.graph
  planar : PlanarCuts A.graph A.rim
  sites : ∃ f, Real E A.graph G A.rim f

def Patch.unfilled (E : Patch k d) : Set (View k) :=
  {s | Typing s ∧ ∀ c, ¬ E.accepts s.word c}

structure Join (k j b : ℕ) where
  added : Patch k b
  output : Fin j → Site k b

def Join.restores (T : Join k j b) (A : Window W k) (B : Window W j) : Prop :=
  ∃ f, Real T.added A.graph B.graph A.rim f ∧ paste A.rim f ∘ T.output = B.rim

def Join.push (T : Join k j b) (U : Set (View k)) := T.added.image T.output U

def Join.pull (T : Join k j b) (X : Set (View j)) := T.added.pre T.output X

variable {T : Join k j b} {A : Window W k} {B : Window W j} {U U' : Set (View k)}

omit [NeZero k] in
theorem Join.push_mono (T : Join k j b) (sub : U ⊆ U') : T.push U ⊆ T.push U' := by
  rintro y ⟨x, hit, rest⟩
  exact ⟨x, sub hit, rest⟩

omit [NeZero k] in
theorem Join.pull_iff : T.push U ⊆ X ↔ U ⊆ T.pull X := image_le

/-- All regions contain the edges of H. A single predicate stable on
H carries the same exterior choice through every intermediate graph. -/
structure Failure (H G : SimpleGraph W) (P : (W → Ink) → Prop) : Prop where
  stable : Stable H P
  no : ∀ p, P p → ¬Vertex.Proper G p

variable [Finite W]

theorem Join.exact (e : T.restores A B) (st : Stable A.graph P) :
    T.push (A.seen P) = B.seen P := by
  obtain ⟨f, h, eq⟩ := e
  unfold push Window.seen
  rw [h.exact_image st, eq]

theorem Located.consistent (r : Located H G E A) (st : Stable H P) :
    Consistent (A.seen P) := actual_consistent (st.larger r.shared)

theorem Located.unfilled (r : Located H G E A) (fail : Failure H G P) :
    A.seen P ⊆ E.unfilled := by
  obtain ⟨f, h⟩ := r.sites
  rintro s ⟨p, ok, mem, rfl⟩
  refine ⟨typed r.planar ok, fun c accept => fail.no _ ?_ ((h.proper ok).mpr accept)⟩
  exact vary (fail.stable.larger r.shared) ok mem (fun _ _ e => h.stays e)

def initial (E : Patch k d) (T : Join k j b) :=
  close (T.push (close E.unfilled))

def restrict (E : Patch k d) (T : Join k j b) (X : Set (View j)) :=
  close (E.unfilled ∩ T.pull X)

def advance {l : ℕ} (E : Patch k d) (S : Join k j b) (T : Join k j l)
    (X : Set (View j)) :=
  close (T.push (restrict E S X))

variable {C : Window W j} {l : ℕ} {S : Join k j l}

theorem Failure.start (fail : Failure H G P) (r : Located H G E A)
    (e : T.restores A B) : B.seen P ⊆ initial E T := by
  have st := fail.stable.larger r.shared
  have sub : A.seen P ⊆ close E.unfilled :=
    goes (r.consistent fail.stable) (r.unfilled fail)
  have both := e
  obtain ⟨_, h, _⟩ := e
  apply goes (X := B.seen P) (actual_consistent (st.larger h.smaller))
  rw [← T.exact both st]
  exact T.push_mono sub

theorem Failure.limit (fail : Failure H G P) (r : Located H G E A)
    (e : T.restores A B) (prior : B.seen P ⊆ X) :
    A.seen P ⊆ restrict E T X := by
  have sub : T.push (A.seen P) ⊆ X := by
    rwa [T.exact e (fail.stable.larger r.shared)]
  exact goes (r.consistent fail.stable) (Set.subset_inter
    (r.unfilled fail) (Join.pull_iff.mp sub))

theorem Failure.step (fail : Failure H G P) (r : Located H G E A)
    (e : T.restores A B) (f : S.restores A C) (prior : B.seen P ⊆ X) :
    C.seen P ⊆ advance E T S X := by
  have st := fail.stable.larger r.shared
  have both := f
  obtain ⟨_, h, _⟩ := f
  apply goes (X := C.seen P) (actual_consistent (st.larger h.smaller))
  rw [← S.exact both st]
  exact S.push_mono (fail.limit r e prior)

end
end FourColor.Augment.Local.Port.Dual.Rolling
