import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceShared

/-!
# Hidden information chosen at arbitrary stages

A hidden bit can be any predicate of the input and the path. Subsequent
operations may branch on it. It is invisible to the final decoder.
A visible batch must respect input order inside the current branch.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

variable {R : X → X → Prop}

def branch (R : X → X → Prop) (q : X → Y) (b : Y) (x y : X) :=
  R x y ∧ q x = b ∧ q y = b

/-- Only comparable pairs reaching a given branch constrain its report. -/
inductive Read : (a : List ℕ) → ℕ → (X → X → Prop) → (X → History a) → Prop
  | done {k : ℕ} {R : X → X → Prop} {q : X → History []} : Read [] k R q
  | showBits {m : ℕ} {a : List ℕ} {k : ℕ} {R : X → X → Prop} {q : X → History (m::a)}
      (mono : Respects R (front ∘ q))
      (next : ∀ b, Read a k (branch R (front ∘ q) b) (rest ∘ q)) :
      Read (m::a) k R q
  | hidden {a : List ℕ} {k : ℕ} {R : X → X → Prop} {q : X → History a} (t : X → Bool)
      (next : ∀ b, Read a k (branch R t b) q) :
      Read a (k+1) R q

theorem Read.label {q : X → History a} (h : Read a k R q) :
    Labelled R q (2^k) := by
  induction h with
  | done =>
    refine ⟨fun _ => 0, fun _ => Nat.two_pow_pos _, fun x y _ _ => ?_⟩
    exact (@Subsingleton.elim Unit _ _ _).le
  | @showBits m a k R q mono _ ih =>
    choose p small inc using ih
    refine ⟨fun x => p (front (q x)) x, fun _ => small _ _, fun x y le eq => ?_⟩
    apply le_iff.mpr
    refine ⟨mono le, fun same => ?_⟩
    dsimp only at eq
    rw [same] at eq
    exact inc _ ⟨le,same,rfl⟩ eq
  | @hidden a k R q t _ ih =>
    choose p small inc using ih
    refine ⟨fun x => p (t x) x + if t x then 2^k else 0, fun x => ?_, fun x y le eq => ?_⟩
    · have h := small (t x) x
      rw [pow_succ]
      dsimp only
      split <;> omega
    · dsimp only at eq
      have same : t x = t y := by
        have hx := small (t x) x
        have hy := small (t y) y
        by_contra ne
        cases e : t x <;> cases f : t y <;> simp only [e,f,Bool.false_eq_true,↓reduceIte] at *
          <;> first | contradiction | omega
      rw [same] at eq
      exact inc _ ⟨le,same,rfl⟩ (Nat.add_right_cancel eq)

theorem read_mono {q : X → History a} (h : Respects R q) : Read a k R q := by
  induction a generalizing R with
  | nil => exact .done
  | cons m a ih =>
    refine .showBits (fun _ _ le => (le_iff.mp (h le)).1) ?_
    intro b
    apply ih
    exact fun _ _ le => (le_iff.mp (h le.1)).2 (le.2.1.trans le.2.2.symm)

theorem read_of_label {q : X → History a} (h : Labelled R q (2^k)) : Read a k R q := by
  induction k generalizing R with
  | zero =>
    obtain ⟨p,hp,inc⟩ := h
    exact read_mono fun x y le => inc le (by have := hp x; have := hp y; simp_all)
  | succ k ih =>
    obtain ⟨p,hp,inc⟩ := h
    let t := fun x => decide (2^k ≤ p x)
    refine .hidden t fun b => ih ⟨fun x => p x - if t x then 2^k else 0,
      fun x => ?_, fun x y le eq => ?_⟩
    · have h := hp x
      rw [pow_succ] at h
      simp only [t,decide_eq_true_eq]
      split <;> omega
    · have same := le.2.1.trans le.2.2.symm
      apply inc le.1
      simp only [t,decide_eq_true_eq] at eq
      have e : 2^k ≤ p x ↔ 2^k ≤ p y := by simpa [t] using same
      split at eq <;> split at eq <;> omega

theorem read_iff {q : X → History a} :
    Read a k R q ↔ Labelled R q (2^k) := ⟨Read.label,read_of_label⟩

theorem later_allows (a : List ℕ) (k : ℕ) :
    Allows (X := X) (Read a k (· ⊆ ·)) (2^k) := by
  rintro q ⟨p,hp,inc⟩
  exact read_of_label ⟨p,hp,fun _ _ le => (inc le).2⟩

theorem later_limits (a : List ℕ) (k : ℕ) :
    Limits (X := X) (Read a k (· ⊆ ·)) (2^k) :=
  fun _ h _ cmp => h.label.packing cmp

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
