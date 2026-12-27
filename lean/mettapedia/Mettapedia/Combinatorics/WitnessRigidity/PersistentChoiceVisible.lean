import Mettapedia.Combinatorics.WitnessRigidity.LexChainsDistribution
import Mettapedia.Combinatorics.WitnessRigidity.LexChainsCode

/-!
# A visible transcript is ordered by its first differing batch

Each batch computes a monotone vector of the available signals. A
reported vector may choose the continuation without restriction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

abbrev History (a : List ℕ) := (table a).X

def front (h : History (m::a)) : Bits m :=
  (ofLex (show Bits m ×ₗ History a from h)).1

def rest (h : History (m::a)) : History a :=
  (ofLex (show Bits m ×ₗ History a from h)).2

def join (b : Bits m) (t : History a) : History (m::a) := toLex (b,t)

theorem join_parts (h : History (m::a)) : join (front h) (rest h) = h := rfl

theorem le_iff {p q : History (m::a)} :
    p ≤ q ↔ front p ≤ front q ∧ (front p = front q → rest p ≤ rest q) := by
  change (show Bits m ×ₗ History a from p) ≤ (show Bits m ×ₗ History a from q) ↔ _
  rw [Prod.Lex.le_iff]
  change front p < front q ∨ front p = front q ∧ rest p ≤ rest q ↔ _
  exact ⟨fun h => h.elim (fun lt => ⟨lt.le, fun eq => (lt.ne eq).elim⟩)
    (fun h => ⟨h.1.le, fun _ => h.2⟩), fun ⟨le,k⟩ =>
    (le.lt_or_eq.imp_right fun eq => ⟨eq,k eq⟩)⟩

variable [Preorder Z]

/-- Every visible history may select a separate monotone map. -/
def Visible : (a : List ℕ) → (Z → History a) → Prop
  | [], _ => True
  | m::a, q => ∃ (b : Z → Bits m) (t : Bits m → Z → History a),
      Monotone b ∧ (∀ r, Visible a (t r)) ∧ ∀ z, q z = join (b z) (t (b z) z)

theorem visible_mono (a : List ℕ) {q : Z → History a} (h : Visible a q) :
    Monotone q := by
  induction a with
  | nil =>
    intro x y _
    change (show Unit from q x) ≤ (show Unit from q y)
    exact (Subsingleton.elim _ _).le
  | cons m a ih =>
    rw [Visible] at h
    obtain ⟨b,t,mono,ht,eq⟩ := h
    intro x y le
    rw [eq,eq,le_iff]
    refine ⟨mono le, fun e => ?_⟩
    change b x = b y at e
    change t (b x) x ≤ t (b y) y
    rw [e]
    exact ih (ht _) le

theorem visible_extension (a : List ℕ) {q : X → History a} {f : X → Z}
    (mono : Respects (compares f) q) :
    ∃ b : Z → History a, Visible a b ∧ ∀ x, b (f x) = q x := by
  induction a generalizing X with
  | nil =>
    refine ⟨fun _ => (), trivial, fun _ => ?_⟩
    exact @Subsingleton.elim Unit _ _ _
  | cons m a ih =>
    obtain ⟨b,mb,eq⟩ := bits_extension (f := f) (q := front ∘ q)
      (fun _ _ le => (le_iff.mp (mono le)).1)
    have each (r : Bits m) :
        ∃ c : Z → History a, Visible a c ∧ ∀ x : {x // b (f x) = r},
          c (f x.val) = rest (q x.val) := by
      apply ih (X := {x // b (f x) = r}) (f := fun x => f x.val) (q := fun x => rest (q x.val))
      intro x y le
      exact (le_iff.mp (mono (x := x.val) (y := y.val) le)).2
        ((eq x.val).symm.trans ((x.property.trans y.property.symm).trans (eq y.val)))
    choose c hc ok using each
    refine ⟨fun z => join (b z) (c (b z) z), ⟨b,c,mb,hc,fun _ => rfl⟩, fun x => ?_⟩
    have e : c (b (f x)) (f x) = rest (q x) := ok _ ⟨x,rfl⟩
    dsimp only
    rw [e, eq]
    exact join_parts _

theorem visible_iff (a : List ℕ) (q : Z → History a) : Visible a q ↔ Monotone q := by
  refine ⟨visible_mono a, fun h => ?_⟩
  obtain ⟨b, hb, eq⟩ := visible_extension a (f := id) (q := q) fun _ _ le => h le
  exact (funext eq : b = q) ▸ hb

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
