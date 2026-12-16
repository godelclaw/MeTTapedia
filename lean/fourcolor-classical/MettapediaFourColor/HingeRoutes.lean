import MettapediaFourColor.HingeEmbedding
import Mettapedia.GSLT.Core.RelationalRouteSemantics
import Mettapedia.GSLT.Core.ProofRelevantPresentation
import Mettapedia.Cybernetics.DistinctionCalculus.PreservationGrade

/-!
# Changing the order of diagonal changes

At every intermediate sphere a surviving colouring uses the very same
vertex values. A site may be changed once. New diagonals persist, so
the endpoint tests are sufficient in every order. The set of possible
continuations detects exactly the vector of inequalities at the tips.
-/

namespace FourColor.HingeCylinder.History

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open Mettapedia.GSLT Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.RelationalRouteSemantics Mettapedia.GSLT.ProofRelevantPresentation
open Mettapedia.Cybernetics.DistinctionCalculus

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev Plan (k n : ℕ) := Finset (Site k n)
variable {k n : ℕ} {A B M : Plan k n}

def Proper (A : Plan k n) (C : V k n → Color) : Prop :=
  ∀ d : D k n, C (origin (· ∈ A) d) ≠
    C (origin (· ∈ A) (CylinderDarts.flip k (rot n) d))

abbrev Field (A : Plan k n) := {C // Proper A C}

/-- Agreement with the actual graph on any realized rotation. -/
theorem native {R : Map k n} {e : D k n ≃ R.D} (h : Realized A R e)
    (C : V k n → Color) :
    Proper A C ↔ ∃ out : (rotationPrimalGraph R).Coloring Color, ∀ x, out x = C x := by
  constructor
  · intro proper
    refine ⟨.mk C ?_,fun _ => rfl⟩
    rintro _ _ ⟨d,rfl,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective d
    rw [h.rev,h.src,h.src]
    exact proper a
  · rintro ⟨out,read⟩ d
    have ne := out.valid (show (rotationPrimalGraph R).Adj
      (R.vertOf (e d)) (R.vertOf (R.alpha (e d))) from ⟨_,rfl,rfl⟩)
    rwa [read,read,h.rev,h.src,h.src] at ne

inductive Step : Plan k n → Plan k n → Type where
  | change (A : Plan k n) (s : Site k n) (fresh : s ∉ A) : Step A (insert s A)

def theory (k n : ℕ) : GSLT.{0} where
  Term := Plan k n
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites a b := Nonempty (Step a b)
  rewrites_resp_left := by
    intro a b c eq step
    subst b
    exact ⟨c,step,rfl⟩
  rewrites_resp_right := by
    intro a b c step eq
    subst c
    exact step

def presentation (k n : ℕ) : StepPresentation (theory k n) where
  Evidence := Step
  erases_iff := fun _ _ => Iff.rfl

def semantics (k n : ℕ) : Semantics.{0,0,0} (@Step k n) where
  State := Field
  step _ a b := PLift (a.val = b.val)

theorem realize_step {R : Map k n} {e : D k n ≃ R.D}
    (h : Realized A R e) (event : (theory k n).Step A B) :
    ∃ (S : Map k n) (f : D k n ≃ S.D), Realized B S f := by
  obtain ⟨step⟩ := (presentation k n).present event
  change Step A B at step
  cases step with
  | change s fresh => exact advance h s fresh

theorem grows (path : Route Step A B) : A ⊆ B ∧ A.card + path.length = B.card := by
  induction path with
  | refl => exact ⟨fun _ h => h,rfl⟩
  | cons event rest ih =>
    cases event with
    | change s fresh =>
      refine ⟨Finset.Subset.trans (Finset.subset_insert _ _) ih.1,?_⟩
      rw [Route.length,← ih.2,Finset.card_insert_of_notMem fresh]
      omega

def mode (C : V k n → Color) (s : Site k n) : Prop :=
  C (tip s false) ≠ C (tip s true)

theorem necessary {C : V k n → Color} (p : Proper B C) (s : Site k n)
    (hs : s ∈ B) : mode C s := by
  have ne := p (slot s false)
  rw [reverse,moved _ s _ hs,moved _ s _ hs] at ne
  exact ne

theorem sufficient (sub : A ⊆ B) {C : V k n → Color} (p : Proper A C)
    (can : ∀ s ∈ B, mode C s) : Proper B C := by
  intro d
  by_cases h : ∃ t, changed (· ∈ B) d t
  · obtain ⟨⟨s,b⟩,hs,rfl⟩ := h
    change C (origin _ (slot s b)) ≠ C (origin _ (CylinderDarts.flip _ _ (slot s b)))
    rw [reverse,moved _ s _ hs,moved _ s _ hs]
    cases b
    · exact can s hs
    · exact (can s hs).symm
  · have old : ¬∃ t, changed (· ∈ A) d t := by
      rintro ⟨t,mem,eq⟩
      exact h ⟨t,sub mem,eq⟩
    rw [(fixed _ h).1,(fixed _ h).2,← (fixed _ old).1,← (fixed _ old).2]
    exact p d

/-- Every intermediate edge occurs at one endpoint or at the other. -/
theorem interval (left : A ⊆ M) (right : M ⊆ B) {C : V k n → Color}
    (p : Proper A C) (q : Proper B C) : Proper M C :=
  sufficient left p fun s hs => necessary q s (right hs)

/-- Rebuild the intermediate fields in the prescribed order, by restriction
of one vertex assignment. No search for colours occurs. -/
def rebuild : {A B : Plan k n} → (p : Route Step A B) → (a : Field A) → (b : Field B) →
    a.val = b.val → (semantics k n).Witness p a b
  | _,_,.refl _,_,_,eq => ⟨⟨Subtype.ext eq⟩⟩
  | A,_,.cons (middle := M) event rest,a,b,eq =>
    let sub : A ⊆ M := by cases event; exact Finset.subset_insert _ _
    let m : Field M := ⟨a.val,interval sub (grows rest).1 a.property (eq.symm ▸ b.property)⟩
    ⟨m,⟨rfl⟩,rebuild rest m b eq⟩

theorem support (path : Route Step A B) (a : Field A) (b : Field B) :
    (semantics k n).Supports path a b ↔ a.val = b.val := by
  refine ⟨?_,fun eq => ⟨rebuild path a b eq⟩⟩
  induction path with
  | refl =>
    rintro ⟨⟨⟨rfl⟩⟩⟩
    rfl
  | cons event rest ih =>
    rintro ⟨⟨m,⟨eq⟩,next⟩⟩
    exact eq.trans (ih m b ⟨next⟩)

/-- Transport the intermediate witnesses as well as both endpoints. -/
def reorder (p q : Route Step A B) : (semantics k n).Replacement p q where
  map := fun {a b} h =>
    rebuild q a b ((support p a b).mp ⟨h⟩)

theorem from_empty (B : Plan k n) : Nonempty (Route Step ∅ B) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨.refl _⟩
  | @insert s S hs ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.append (.cons (.change S s hs) (.refl _))⟩

/-- All future yes/no queries, indexed by the actual sequence. -/
def answers (a : Field A) : ∀ B : Plan k n, Route Step A B → Prop :=
  fun B p => ∃ b : Field B, (semantics k n).Supports p a b

theorem answers_iff (a : Field A) (p : Route Step A B) :
    answers a B p ↔ ∀ s ∈ B, mode a.val s := by
  constructor
  · rintro ⟨b,h⟩
    rw [(support p a b).mp h]
    exact necessary b.property
  · intro test
    let b : Field B := ⟨_,sufficient (grows p).1 a.property test⟩
    exact ⟨b,(support p a b).mpr rfl⟩

/-- A difference at an unselected site can be exposed by a one-step
query. A selected site is already known to have distinct tips. -/
theorem distinguish (a b : Field A) :
    answers a = answers b ↔ mode a.val = mode b.val := by
  constructor
  · intro same
    funext s
    by_cases h : s ∈ A
    · exact propext (iff_of_true (necessary a.property s h) (necessary b.property s h))
    let p : Route Step A (insert s A) := .cons (.change A s h) (.refl _)
    have one (c : Field A) : answers c _ p ↔ mode c.val s := by
      rw [answers_iff,Finset.forall_mem_insert]
      exact and_iff_left (necessary c.property)
    exact propext (by rw [← one a,← one b,same])
  · intro same
    funext B p
    exact propext (by rw [answers_iff, answers_iff, same])

/-- The two crisp observers induce identical distances. -/
theorem exact_observer (A : Plan k n) :
    Tolerance.DistortsAtMost
      (Tolerance.ofReport (fun a : Field A => mode a.val))
      (Tolerance.ofReport (@answers k n A)) id 0 := by
  intro a b
  simp [Tolerance.distance,Tolerance.ofReport,distinguish]

/-- Every route has a single common witness on every original even-width
cylinder. Every stage is interpreted on its own actual sphere. -/
theorem all_orders (B : Plan k n) (even : (n + 5) % 2 = 0) :
    ∃ (a : Field (∅ : Plan k n)) (b : Field B),
      Nonempty (Route Step ∅ B) ∧ (∀ p : Route Step ∅ B, (semantics k n).Supports p a b) ∧
      ∀ (M : Plan k n), ∃ (R : Map k n) (e : D k n ≃ R.D),
        Realized M R e ∧ ∃ c : (rotationPrimalGraph R).Coloring Color, ∀ x, c x = a.val x := by
  let common (M : Plan k n) : Field M := ⟨colour,simultaneous _ even⟩
  refine ⟨common ∅,common B,from_empty B,fun p => (support p _ _).mpr rfl,?_⟩
  intro M
  obtain ⟨R,e,h⟩ := realize M
  exact ⟨R,e,h,(native h _).mp (common M).property⟩

open CylinderDarts TriangleHinge

/-- On every unused face pair the bit is precisely agreement of its two
oriented turns, even after other sites have changed. -/
theorem turns (a : Field A) (s : Site k n) (hs : s ∉ A) :
    let x := a.val (tip s false)
    let y := a.val (tip s true)
    let z := a.val (source k (rot n) (slot s true))
    let w := a.val (source k (rot n) (slot s false))
    mode a.val s ↔ turn z w x = turn w z y := by
  intro x y z w
  obtain ⟨R,e,h⟩ := realize A
  obtain ⟨C,eq⟩ := (native h _).mp a.property
  have side {d : D k n} (own : owns s d) :
      a.val (source k (rot n) d) ≠ a.val (source k (rot n) (face k d)) := by
    have ne := C.valid (show (rotationPrimalGraph R).Adj (R.vertOf (e d))
      (R.vertOf (R.alpha (e d))) from ⟨_,rfl,rfl⟩)
    rwa [eq,eq,← R.vert_phi_eq_vert_alpha,live h s hs own,h.src,h.src,
      untouched A s hs own,untouched A s hs (d := face k d) own] at ne
  have pair (b : Bool) :
      a.val (source k (rot n) (slot s b)) ≠ a.val (source k (rot n) (slot s (!b))) ∧
      a.val (source k (rot n) (slot s (!b))) ≠ a.val (tip s (!b)) ∧
      a.val (tip s (!b)) ≠ a.val (source k (rot n) (slot s b)) := by
    have p := side (mine s b)
    have q := side (d := face k (slot s b)) (mine s b)
    have r := side (d := face k (face k (slot s b))) (mine s b)
    rw [← reverse_source_target,reverse] at p
    rw [corner,← reverse_source_target,reverse] at q
    rw [corner,face_cube] at r
    exact ⟨p,q,r⟩
  have legal : TriangleHinge.legal x z y w :=
    ⟨(pair true).2.2,(pair false).2.1,(pair false).2.2,(pair true).2.1,(pair true).1⟩
  exact (switch_iff legal).2.2.2

/-- A fixed colouring survives a route exactly when every new pair
has equal turns as seen on the initial map. -/
theorem turn_test (a : Field A) (p : Route Step A B) :
    answers a B p ↔ ∀ s ∈ B, s ∉ A →
      turn (a.val (source k (rot n) (slot s true))) (a.val (source k (rot n) (slot s false)))
        (a.val (tip s false)) =
      turn (a.val (source k (rot n) (slot s false))) (a.val (source k (rot n) (slot s true)))
        (a.val (tip s true)) := by
  rw [answers_iff]
  constructor
  · exact fun h s mem fresh => (turns a s fresh).mp (h s mem)
  · intro test s mem
    by_cases h : s ∈ A
    · exact necessary a.property s h
    · exact (turns a s h).mpr (test s mem h)

private def alternatePole : V k n → Color
  | .inl (r,i) => paint r.val i.val
  | .inr false => paint 1 1
  | .inr true => paint (k+2) 0

private theorem pole_base (even : (n + 5) % 2 = 0) :
    Proper (∅ : Plan k n) alternatePole := by
  intro d
  have h := fixed (· ∈ (∅ : Plan k n)) (d := d) (by simp [changed])
  rw [h.1,h.2,reverse_source_target]
  rcases d with ⟨⟨kind,p⟩,i⟩
  have alt := alternate even i
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;> apply paint_ne <;>
      (try simp only [Fin.val_zero,Fin.val_last]) <;> omega
  · cases side <;> fin_cases p <;>
      apply paint_ne <;> (try simp only [upper,lower,Fin.val_castSucc,Fin.val_succ]) <;> omega

/-- Even after an arbitrary set of changes, the answer to every future
test can agree while the colour at exactly one pole differs. -/
theorem pole_invisible (A : Plan k n) (even : (n + 5) % 2 = 0) :
    ∃ a b : Field A, answers a = answers b ∧
      a.val (.inr false) ≠ b.val (.inr false) ∧
      ∀ v, v ≠ .inr false → a.val v = b.val v := by
  let a : Field A := ⟨colour,simultaneous _ even⟩
  have same : mode (alternatePole (k := k) (n := n)) = mode a.val := by
    funext s
    rfl
  let b : Field A := ⟨alternatePole,sufficient (Finset.empty_subset _) (pole_base even)
    (by rw [same]; exact necessary a.property)⟩
  refine ⟨a,b,(distinguish a b).mpr same.symm,?_,?_⟩
  · change Color.c2 ≠ Color.c3
    decide
  · rintro (⟨r,i⟩|(_|_)) h
    · rfl
    · exact (h rfl).elim
    · rfl

end
end FourColor.HingeCylinder.History
