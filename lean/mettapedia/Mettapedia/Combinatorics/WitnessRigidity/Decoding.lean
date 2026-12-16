import Mettapedia.Combinatorics.WitnessRigidity.Restrictions

/-!
# Each survivor code gives a different Boolean function

The all-positive and all-negative settings of the block literals test
every live restriction at once. Fix one side to the neutral setting
to recover the other child of a live restriction.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {D E : Diagram} {a b p : Bool}

/-- Joint witnesses of nonconstancy, including for codes not reached by this tree. -/
structure Decoder (D : Diagram) where
  readLive : D.Live → D.Base → Bool
  setting : Bool → D.Base
  reads : ∀ i b, readLive i (setting b) = b
  unique : Function.Injective readLive

namespace Decoder

variable (f : Decoder D) (g : Decoder E)

def read : Code D.Live → D.Base → Bool
  | .inl b => fun _ => b
  | .inr i => f.readLive i

theorem injective : Function.Injective f.read := by
  rintro (b|i) (d|j) h
  · exact congrArg Sum.inl (congrFun h (f.setting false))
  · have := congrFun h (f.setting (!b))
    simp [read,reads] at this
  · have := congrFun h (f.setting (!d))
    simp [read,reads] at this
  · exact congrArg Sum.inr (f.unique h)

def combine (a : Bool) : Branch D.Live E.Live → D.Base × E.Base → Bool
  | .inl i, x => f.readLive i x.1
  | .inr (.inl j), x => g.readLive j x.2
  | .inr (.inr (i,j)), x => gate a (f.readLive i x.1) (g.readLive j x.2)

variable {L R : Type}

def first (a : Bool) : Branch L R → Code L
  | .inl i | .inr (.inr (i,_)) => .inr i
  | .inr (.inl _) => .inl (!a)

def second (a : Bool) : Branch L R → Code R
  | .inr (.inl j) | .inr (.inr (_,j)) => .inr j
  | .inl _ => .inl (!a)

theorem recover (a : Bool) (x : Branch L R) :
    step a (first a x) (second a x) = .inr x := by
  rcases x with (i|j|⟨i,j⟩) <;> cases a <;> rfl

theorem test_left (a : Bool) (x : Branch D.Live E.Live) (i : D.Base) :
    f.combine g a x (i,g.setting (!a)) = f.read (first a x) i := by
  rcases x with (k|l|⟨k,l⟩) <;> simp [combine,reads,first,read]

theorem test_right (a : Bool) (x : Branch D.Live E.Live) (j : E.Base) :
    f.combine g a x (f.setting (!a),j) = g.read (second a x) j := by
  rcases x with (k|l|⟨k,l⟩) <;> simp [combine,reads,second,read]

def join (a : Bool) : Decoder (node a D E) where
  readLive := f.combine g a
  setting b := (f.setting b,g.setting b)
  reads := by
    rintro (i|j|⟨i,j⟩) b <;> simp [combine,reads]
  unique := by
    intro x y h
    change Branch D.Live E.Live at x y
    have e : first a x = first a y := f.injective (by
      funext i
      rw [← test_left f g, ← test_left f g,h])
    have e' : second a x = second a y := g.injective (by
      funext j
      rw [← test_right f g, ← test_right f g,h])
    exact Sum.inr.inj ((recover a x).symm.trans (by rw [e,e',recover]; rfl))

theorem step_read (a : Bool) (x : Code D.Live) (y : Code E.Live)
    (i : D.Base) (j : E.Base) :
    (f.join g a).read (step a x y) (i,j) = gate a (f.read x i) (g.read y j) := by
  rcases x with b|k <;> rcases y with d|l
  · rfl
  · rcases show b = a ∨ b = !a by cases b <;> cases a <;> decide with rfl|rfl
    · simp [step,read]
    · simp [step,read,join,combine]
  · rcases show d = a ∨ d = !a by cases d <;> cases a <;> decide with rfl|rfl
    · simp [step,read]
    · simp [step,read,join,combine]
  · rfl

end Decoder

theorem Formula.decoder (t : Formula D) :
    ∃ f : Decoder D, ∀ w i, f.read (D.cut w) i = D.eval w i := by
  induction t with
  | inner s =>
    refine ⟨⟨fun _ i => i ^^ s,fun b => b ^^ s,?_,?_⟩,fun _ _ => rfl⟩
    · intro i b
      cases b <;> cases s <;> rfl
    · intro i j _
      change Unit at i j
      rfl
  | outer s =>
    refine ⟨⟨fun i => (nomatch i),fun _ => (),?_,?_⟩,fun _ _ => rfl⟩
    · rintro ⟨⟩
    · rintro ⟨⟩
  | @node a D E _ _ ih ik =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,k⟩ := ik
    refine ⟨f.join g a,?_⟩
    rintro ⟨w,v⟩ ⟨i,j⟩
    exact (f.step_read g a (D.cut w) (E.cut v) i j).trans (by rw [h,k]; rfl)

theorem Formula.eval_iff (t : Formula D) {w v : D.Out} :
    D.eval w = D.eval v ↔ D.cut w = D.cut v := by
  obtain ⟨f,h⟩ := t.decoder
  rw [← funext (h w),← funext (h v),f.injective.eq_iff]

open scoped Classical in
noncomputable def Diagram.count (D : Diagram) (s : Finset D.Out) : ℕ := (s.image D.eval).card

theorem Formula.count_eq (t : Formula D) (s : Finset D.Out) [DecidableEq (Code D.Live)] :
    D.count s = (s.image D.cut).card := by
  classical
  obtain ⟨f,h⟩ := t.decoder
  have e : D.eval = f.read ∘ D.cut := (funext fun w => funext (h w)).symm
  unfold Diagram.count
  rw [e, ← image_image, card_image_of_injective _ f.injective]

theorem Formula.bound (t : Formula D) (s : Finset D.Out) :
    D.count s ≤ 2 ^ D.c + 1 := by
  classical
  rw [t.count_eq, ← t.code_card]
  exact card_le_univ _

theorem Formula.full_iff (t : Formula D) (s : Finset D.Out) :
    D.count s = 2 ^ D.c + 1 ↔ ∀ r, ∃ w ∈ s, D.cut w = r := by
  classical
  rw [t.count_eq, ← t.code_card, card_eq_iff_eq_univ]
  simp [eq_univ_iff_forall]

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
