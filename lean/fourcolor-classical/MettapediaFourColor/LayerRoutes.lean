import MettapediaFourColor.LayerComponents
import MettapediaFourColor.HingeRoutes

/-! # Exact shared phase constraints for hinge queries

A query requests a given equality or inequality at two ports. A route
accumulates such tests on one fixed complete field. This semantics concerns
colour compatibility. Admissibility of a geometric flip is separate.
-/
namespace FourColor.Layer
open Mettapedia.GraphTheory.FourColor
open Mettapedia.GSLT Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.RelationalRouteSemantics Mettapedia.GSLT.ProofRelevantPresentation
open Mettapedia.Cybernetics.DistinctionCalculus

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} (G : SimpleGraph V) (p q : V → F2)

structure Query (V : Type) where
  x : V
  y : V
  equal : Bool

abbrev Phase := Part G p → F2

/-- Two occurrences in the same component read the same variable. -/
def accepts (f : Phase G p) (a : Query V) : Prop :=
  (p a.x = p a.y ∧ f (part G p a.x) + f (part G p a.y) = q a.x + q a.y) ↔ a.equal = true

theorem read (f : Phase G p) (a : Query V) :
    accepts G p q f a ↔ (paint G p q f a.x = paint G p q f a.y ↔ a.equal = true) := by
  unfold accepts paint
  rw [Prod.mk.injEq]
  have swap : ∀ i j k l : F2, i+j=k+l ↔ k+i=l+j := by decide +kernel
  rw [swap]

inductive Ask : List (Query V) → List (Query V) → Type where
  | push (a : Query V) (l : List (Query V)) : Ask l (a::l)

def queries (V : Type) : GSLT.{0} where
  Term := List (Query V)
  equations := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  rewrites a b := Nonempty (Ask a b)
  rewrites_resp_left := by rintro a b c rfl e; exact ⟨c,e,rfl⟩
  rewrites_resp_right := by intro a b c e eq; subst c; exact e

def steps (V : Type) : StepPresentation (queries V) where
  Evidence := Ask
  erases_iff := fun _ _ => Iff.rfl

def passes (f : Phase G p) (l : List (Query V)) :=
  ∀ a ∈ l, accepts G p q f a

def semantics : Semantics.{0,0,0} (@Ask V) where
  State _ := Phase G p
  step := fun {_ b} _ f g => PLift (f = g ∧ passes G p q f b)

def schedule : (l : List (Query V)) → Route Ask [] l
  | [] => .refl _
  | a::l => (schedule l).append (.cons (.push a l) (.refl _))

theorem monotone {l m : List (Query V)} (r : Route Ask l m) : ∀ t ∈ l, t ∈ m := by
  induction r with
  | refl => exact fun _ h => h
  | cons e _ ih => cases e; exact fun t ht => ih t (List.mem_cons_of_mem _ ht)

theorem exact_route {l m : List (Query V)} (r : Route Ask l m) (f g : Phase G p)
    (start : passes G p q f l) :
    (semantics G p q).Supports r f g ↔ f = g ∧ passes G p q f m := by
  induction r generalizing f with
  | refl =>
    constructor
    · rintro ⟨⟨⟨eq⟩⟩⟩
      exact ⟨eq,start⟩
    · rintro ⟨rfl,_⟩
      exact ⟨⟨⟨rfl⟩⟩⟩
  | cons event rest ih =>
    cases event with
    | push a =>
      have sub := monotone rest
      constructor
      · rintro ⟨⟨u,⟨eq,ok⟩,after⟩⟩
        subst u
        exact (ih f ok).mp ⟨after⟩
      · rintro ⟨eq,ok⟩
        have now : passes G p q f _ := fun t ht => ok t (sub _ ht)
        obtain ⟨after⟩ := (ih f now).mpr ⟨eq,ok⟩
        exact ⟨⟨f,⟨rfl,now⟩,after⟩⟩

def answers (f : Phase G p) (l : List (Query V)) : Prop :=
  ∃ g, (semantics G p q).Supports (schedule l) f g

theorem answers_iff (f : Phase G p) (l : List (Query V)) :
    answers G p q f l ↔ passes G p q f l := by
  simp only [answers,exact_route G p q (schedule l) f _ (by simp [passes])]
  simp

theorem observer (f g : Phase G p) :
    answers G p q f = answers G p q g ↔ accepts G p q f = accepts G p q g := by
  constructor
  · intro eq
    funext a
    have e := congrFun eq [a]
    simpa only [propext (answers_iff G p q _ _),passes,List.forall_mem_singleton] using e
  · intro eq
    funext l
    exact propext (by rw [answers_iff,answers_iff,passes,passes,eq])

theorem exact_observer :
    Tolerance.DistortsAtMost
      (Tolerance.ofReport (accepts G p q))
      (Tolerance.ofReport (answers G p q)) id 0 := by
  intro a b
  simp [Tolerance.distance,Tolerance.ofReport,observer]

/-- Joint feasibility includes a single complete colouring, and every
proper completion of this first bit satisfying the tests is represented. -/
theorem joint (base : Alternates G p q) (l : List (Query V)) :
    (∃ f, answers G p q f l) ↔
    ∃ r, Alternates G p r ∧ ∀ a ∈ l,
      ((p a.x,r a.x) = (p a.y,r a.y) ↔ a.equal = true) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun v => (paint G p q f v).2,(phases G p q base _).mpr ⟨f,fun _ => rfl⟩,?_⟩
    exact fun a ha => (read G p q f a).mp ((answers_iff G p q f l).mp h a ha)
  · rintro ⟨r,b,h⟩
    obtain ⟨f,eq⟩ := (phases G p q base r).mp b
    refine ⟨f,(answers_iff G p q f l).mpr fun a ha => (read G p q f a).mpr ?_⟩
    have e := h a ha
    rw [eq,eq] at e
    exact e

def name : Mettapedia.GraphTheory.FourColor.Color ↪ FourColor.Color :=
  (Fintype.equivOfCardEq (by decide +kernel)).toEmbedding

theorem diagonal (f : Phase G p) (x y : V) (z w : FourColor.Color)
    (ok : TriangleHinge.legal (name (paint G p q f x)) z (name (paint G p q f y)) w) :
    accepts G p q f ⟨x,y,false⟩ ↔
      TriangleHinge.turn z w (name (paint G p q f x)) =
        TriangleHinge.turn w z (name (paint G p q f y)) := by
  rw [← (TriangleHinge.switch_iff ok).2.2.2,read]
  simp

end
end FourColor.Layer
