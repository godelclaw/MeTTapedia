import MettapediaFourColor.LocalPortPackInsert

/-!
# A transfer rule for arbitrarily many pairs

The sites in a pair must use different colours, avoiding two
colours that can vary from pair to pair. Consecutive pairs meet across
an edge. A pair transmits an
allowed input unchanged at its far end. At a forbidden input there is
a choice, and we choose an output different from the final terminal.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Packs (spare avoids)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

abbrev Pair := Ink × Ink

def Free (g : Pair) (x : Ink) := x ≠ g.1 ∧ x ≠ g.2

def Step (g : Pair) (a : Ink) (y : Pair) :=
  a ≠ y.1 ∧ Free g y.1 ∧ y.1 ≠ y.2 ∧ Free g y.2

/-- A proof records every pair in order. -/
inductive Paint : Ink → List Pair → Ink → List Pair → Prop
  | nil {a b} : a ≠ b → Paint a [] b []
  | cons {a g s b y r} : Step g a y → Paint y.2 s b r → Paint a (g::s) b (y::r)

variable {a b c h : Ink} {g y : Pair} {s r : List Pair}

theorem transmits (st : Step g a y) (apart : g.1 ≠ g.2) (acc : Free g a) : y.2 = a := by
  obtain ⟨d,e⟩ := g
  obtain ⟨u,v⟩ := y
  exact (show ∀ d e u v a : Ink, Step (d,e) a (u,v) → d ≠ e →
    Free (d,e) a → v = a from by unfold Step Free; decide +kernel) d e u v a st apart acc

def choose (g : Pair) (a b : Ink) : Pair :=
  let v := if a = g.1 ∨ a = g.2 then spare g.1 g.2 b else a
  (spare g.1 g.2 v, v)

theorem legal (g : Pair) (a b : Ink) : Step g a (choose g a b) := by
  unfold choose
  dsimp only
  split
  next h =>
    obtain ⟨v,w,_⟩ := avoids g.1 g.2 b
    obtain ⟨i,j,k⟩ := avoids g.1 g.2 (spare g.1 g.2 b)
    exact ⟨h.elim (fun l => l ▸ i.symm) (fun l => l ▸ j.symm),⟨i,j⟩,k,v,w⟩
  next h =>
    obtain ⟨i,j,k⟩ := avoids g.1 g.2 a
    exact ⟨k.symm,⟨i,j⟩,k,fun v => h (.inl v),fun v => h (.inr v)⟩

theorem last_test (g : Pair) (a b : Ink) :
    (choose g a b).2 ≠ b ↔ (a ≠ b ∨ a = g.1 ∨ a = g.2) := by
  by_cases e : a = g.1 ∨ a = g.2
  · simp only [choose,ite_eq_left e]
    exact iff_of_true (avoids g.1 g.2 b).2.2 (.inr e)
  simp only [choose,ite_eq_right e]
  exact ⟨Or.inl,fun h => h.resolve_right e⟩

theorem competitor (st : Step g a y) (apart : g.1 ≠ g.2) (fin : y.2 ≠ b) :
    a ≠ b ∨ a = g.1 ∨ a = g.2 := by
  by_cases e : a = g.1 ∨ a = g.2
  · exact .inr e
  have t := transmits st apart ⟨fun f => e (.inl f),fun f => e (.inr f)⟩
  exact .inl (t ▸ fin)

def paint (a : Ink) (s : List Pair) (b : Ink) : List Pair :=
  match s with
  | [] => []
  | g :: t => let y := choose g a b; y :: paint y.2 t b

def Pass (a : Ink) (s : List Pair) (b : Ink) :=
  a ≠ b ∨ ∃ g ∈ s, a = g.1 ∨ a = g.2

theorem construct (ok : Pass a s b) : Paint a s b (paint a s b) := by
  induction s generalizing a with
  | nil =>
    apply Paint.nil
    exact ok.resolve_right (by simp)
  | cons g s ih =>
    refine .cons (legal g a b) (ih ?_)
    by_cases q : a = g.1 ∨ a = g.2
    · exact .inl (by simp only [choose,ite_eq_left q]; exact (avoids g.1 g.2 b).2.2)
    simp only [choose,ite_eq_right q]
    rcases ok with f|⟨y,m,r⟩
    · exact .inl f
    rcases List.mem_cons.mp m with rfl|u
    · exact (q r).elim
    exact .inr ⟨_,u,r⟩

theorem necessary (h : Paint a s b r) (apart : ∀ g ∈ s, g.1 ≠ g.2) : Pass a s b := by
  induction h with
  | nil e => exact .inl e
  | @cons a g s b y r st _ ih =>
    by_cases q : a = g.1 ∨ a = g.2
    · exact .inr ⟨g,List.mem_cons_self ..,q⟩
    have e := transmits st (apart _ (List.mem_cons_self ..))
      ⟨fun f => q (.inl f),fun f => q (.inr f)⟩
    have k := ih (fun i m => apart i (List.mem_cons_of_mem _ m))
    rw [e] at k
    exact k.imp_right fun ⟨i,m,l⟩ => ⟨i,List.mem_cons_of_mem _ m,l⟩

theorem exact_rule (apart : ∀ g ∈ s, g.1 ≠ g.2) :
    (∃ r, Paint a s b r) ↔ Pass a s b :=
  ⟨fun ⟨_,v⟩ => necessary v apart,fun q => ⟨_,construct q⟩⟩

theorem append (a b : Ink) (s t : List Pair) :
    Pass a (s ++ t) b ↔ Pass a s b ∨ Pass a t b := by
  simp only [Pass,List.mem_append,or_and_right,exists_or]
  exact (show ∀ x y z : Prop, (x ∨ y ∨ z) ↔ (x ∨ y) ∨ (x ∨ z) by
    intro x y z
    constructor
    · rintro (a|a|a)
      exacts [.inl (.inl a),.inl (.inr a),.inr (.inr a)]
    rintro ((a|a)|(a|a))
    exacts [.inl a,.inr (.inl a),.inl a,.inr (.inr a)]) _ _ _

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired
