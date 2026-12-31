import MettapediaFourColor.LocalPortPushRotate

/-!
# Colour changes on a diamond between two four-sided caps

The combinatorial model here uses the open triangulations of Figures 4 and 5
in James A. Tilley, *The Birkhoff Diamond as Double Agent*, arXiv:1809.02807.
The common side of the two quadrilaterals has been removed. The two
endpoints are 0 and 1. In order down the two rails the other boundary
vertices of the diamond are 2,3,4 and 5,6,7. Vertices 8 and 9 are interior.

A round uses one permutation on a subset of the vertices and leaves a
proper colouring. We charge a round even if its support is disconnected.
The special case of a transposition allows an arbitrary union of ordinary
two-colour components. The same choice at a vertex is used on every edge.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
abbrev C := Fin 4
abbrev Perm := Equiv.Perm C
abbrev Stem := Fin 10 → C

def Core (p : Stem) : Prop :=
  p 0 ≠ p 2 ∧ p 0 ≠ p 3 ∧ p 0 ≠ p 4 ∧
  p 1 ≠ p 5 ∧ p 1 ≠ p 6 ∧ p 1 ≠ p 7 ∧
  p 2 ≠ p 3 ∧ p 3 ≠ p 4 ∧ p 5 ≠ p 6 ∧ p 6 ≠ p 7 ∧
  p 2 ≠ p 5 ∧ p 4 ≠ p 7 ∧ p 8 ≠ p 9 ∧
  p 8 ≠ p 2 ∧ p 8 ≠ p 3 ∧ p 8 ≠ p 5 ∧ p 8 ≠ p 6 ∧
  p 9 ≠ p 3 ∧ p 9 ≠ p 4 ∧ p 9 ≠ p 6 ∧ p 9 ≠ p 7

/-- An interface at vertices x,y,a,b and a complete internal assignment. -/
abbrev Panel (A : Type) := C → C → C → C → (A → C) → Prop

structure Field (A B : Type) where
  stem : Stem
  north : A → C
  south : B → C

variable {A B A' B' : Type} {D : Panel A} {E : Panel B} {w z : Field A B} {k : ℕ}

def Valid (D : Panel A) (E : Panel B) (w : Field A B) : Prop :=
  Core w.stem ∧
  D (w.stem 0) (w.stem 1) (w.stem 2) (w.stem 5) w.north ∧
  E (w.stem 0) (w.stem 1) (w.stem 4) (w.stem 7) w.south

def Mix {T : Type} (σ : Perm) (u v : T → C) :=
  ∀ i, v i = u i ∨ v i = σ (u i)

def Changes (σ : Perm) (w z : Field A B) :=
  Mix σ w.stem z.stem ∧ Mix σ w.north z.north ∧ Mix σ w.south z.south

def Closed (w : Field A B) := w.stem 0 = w.stem 1

/-- A witness consists of at most k rounds including the complete assignments. -/
inductive Escape (D : Panel A) (E : Panel B) : ℕ → Field A B → Prop
  | stop {n p} : Valid D E p → ¬ Closed p → Escape D E n p
  | step {n p q} (σ : Perm) : Valid D E p → Changes σ p q →
      Escape D E n q → Escape D E (n+1) p

theorem Escape.mono (h : Escape D E k w) {m : ℕ} (le : k ≤ m) : Escape D E m w := by
  induction h generalizing m with
  | stop g e => exact .stop g e
  | step σ g a _ ih =>
    cases m with
    | zero => omega
    | succ n => exact .step σ g a (ih (by omega))

def Substitute (D : Panel A) (D' : Panel A') (f : A' → A) :=
  ∀ ⦃x y a b p⦄, D x y a b p → D' x y a b (p ∘ f)

def Field.pull (w : Field A B) (f : A' → A) (g : B' → B) : Field A' B' :=
  ⟨w.stem,w.north ∘ f,w.south ∘ g⟩

theorem Escape.pull {D' : Panel A'} {E' : Panel B'} {f : A' → A} {g : B' → B}
    (h : Escape D E k w) (a : Substitute D D' f) (b : Substitute E E' g) :
    Escape D' E' k (w.pull f g) := by
  induction h with
  | stop d e => exact .stop ⟨d.1,a d.2.1,b d.2.2⟩ e
  | @step n p q σ d m _ ih =>
    exact .step (q := q.pull f g) σ ⟨d.1,a d.2.1,b d.2.2⟩
      ⟨m.1,fun i => m.2.1 (f i),fun j => m.2.2 (g j)⟩ ih

def Stable (D : Panel A) :=
  ∀ (σ : Perm) ⦃x y a b p⦄, D x y a b p → D (σ x) (σ y) (σ a) (σ b) (σ ∘ p)

def Field.paint (w : Field A B) (σ : Perm) : Field A B :=
  ⟨σ ∘ w.stem,σ ∘ w.north,σ ∘ w.south⟩

theorem Valid.paint (h : Valid D E w) (d : Stable D) (e : Stable E) (σ : Perm) :
    Valid D E (w.paint σ) := by
  refine ⟨?_,d σ h.2.1,e σ h.2.2⟩
  simpa only [Core,Field.paint,Function.comp_apply,ne_eq,σ.injective.eq_iff] using h.1

def conj (σ τ : Perm) : Perm := (σ.symm.trans τ).trans σ

theorem Changes.paint {τ : Perm} (h : Changes τ w z) (σ : Perm) :
    Changes (conj σ τ) (w.paint σ) (z.paint σ) := by
  have aux {T : Type} {p q : T → C} (m : Mix τ p q) :
      Mix (conj σ τ) (σ ∘ p) (σ ∘ q) := by
    intro i
    simpa only [Function.comp_apply,conj,Equiv.trans_apply,Equiv.symm_apply_apply,
      σ.injective.eq_iff] using m i
  exact ⟨aux h.1,aux h.2.1,aux h.2.2⟩

theorem Escape.paint (h : Escape D E k w) (d : Stable D) (e : Stable E) (σ : Perm) :
    Escape D E k (w.paint σ) := by
  induction h with
  | stop g n => exact .stop (g.paint d e σ) (fun a => n (σ.injective a))
  | step τ g m _ ih => exact .step _ (g.paint d e σ) (m.paint σ) ih

def rev : Fin 10 → Fin 10 := ![0,1,4,3,2,7,6,5,9,8]

def Field.mirror (w : Field A B) : Field B A :=
  ⟨w.stem ∘ rev,w.south,w.north⟩

theorem Valid.mirror (h : Valid D E w) : Valid E D w.mirror := by
  refine ⟨?_,h.2.2,h.2.1⟩
  have a := h.1
  simp only [Core,Field.mirror,Function.comp_apply,rev,Matrix.cons_val] at *
  grind

theorem Changes.mirror {σ : Perm} (h : Changes σ w z) :
    Changes σ w.mirror z.mirror :=
  ⟨fun i => h.1 (rev i),h.2.2,h.2.1⟩

theorem Escape.mirror (h : Escape D E k w) : Escape E D k w.mirror := by
  induction h with
  | stop g a => exact .stop g.mirror a
  | step σ d m _ ih => exact .step σ d.mirror m.mirror ih

@[simp] theorem Field.mirror_twice (w : Field A B) : w.mirror.mirror = w := by
  have hh : w.stem ∘ rev ∘ rev = w.stem := by funext i; fin_cases i <;> rfl
  change Field.mk (w.stem ∘ rev ∘ rev) w.north w.south = w
  rw [hh]

@[simp] theorem Field.repaint (w : Field A B) (σ : Perm) :
    (w.paint σ).paint σ.symm = w := by simp [paint,Function.comp_def]
end FourColor.Augment.Local.Port.Door
