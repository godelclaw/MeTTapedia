import MettapediaFourColor.LocalPalette

/-! # Replay switches on whole exterior components -/
namespace FourColor.Augment.Local.Palette

variable {n : ℕ}

def arc (g : Net n) (i j : Fin n) : Prop := (g i).testBit j.val = true

def allowed (hole : Fin n) (p : Fin n → Dye) (a b : Dye) (i : Fin n) :=
  i ≠ hole ∧ (p i = a ∨ p i = b)

def link (g : Net n) (hole : Fin n) (p : Fin n → Dye) (a b : Dye) (i j : Fin n) :=
  arc g i j ∧ allowed hole p a b j

def flip (p : Fin n → Dye) (a b : Dye) (s : List (Fin n)) (i : Fin n) : Dye :=
  if i ∈ s then (if p i = a then b else a) else p i

open scoped Classical in
def Switch (g : Net n) (hole : Fin n) (p q : Fin n → Dye) (a b : Dye) (r : Fin n) :=
  a ≠ b ∧ allowed hole p a b r ∧
  ∀ i, q i = if Relation.ReflTransGen (link g hole p a b) r i then
    (if p i = a then b else a) else p i

def Spans (g : Net n) (hole : Fin n) (p : Fin n → Dye) (a b : Dye) (s : List (Fin n)) :=
  a ≠ b ∧ (∀ i ∈ s, allowed hole p a b i) ∧ s.IsChain (arc g) ∧
  ∀ i ∈ s, ∀ j, link g hole p a b i j → j ∈ s

private theorem reach {r i : Fin n} {R : Fin n → Fin n → Prop} {s : List (Fin n)}
    (z : (r::s).IsChain R) (u : i ∈ r::s) : Relation.ReflTransGen R r i := by
  induction s generalizing r with
  | nil => simp only [List.mem_singleton] at u; exact u ▸ .refl
  | cons j s ih =>
    rcases List.mem_cons.mp u with h | h
    · exact h ▸ .refl
    obtain ⟨e,w⟩ := List.isChain_cons_cons.mp z
    exact .head e (ih w h)

theorem Spans.step {g : Net n} {hole r : Fin n} {p : Fin n → Dye} {a b : Dye}
    {s : List (Fin n)} (h : Spans g hole p a b (r::s)) :
    Switch g hole p (flip p a b (r::s)) a b r := by
  obtain ⟨d,l,q,c⟩ := h
  refine ⟨d,l _ List.mem_cons_self,?_⟩
  intro i
  have t : i ∈ r::s ↔ Relation.ReflTransGen (link g hole p a b) r i := by
    constructor
    · intro u
      suffices v : (r::s).IsChain (link g hole p a b) from reach v u
      generalize r::s = w at q l ⊢
      clear c
      induction w with
      | nil => exact .nil
      | cons x w ih =>
        cases w with
        | nil => exact .singleton _
        | cons y w =>
          exact List.isChain_cons_cons.mpr
            ⟨⟨(List.isChain_cons_cons.mp q).1,l y (by simp)⟩,
              ih q.tail (fun i z => l i (List.mem_cons_of_mem _ z))⟩
    intro w
    induction w with
    | refl => exact List.mem_cons_self
    | tail _ e ih => exact c _ ih _ e
  unfold flip
  classical
  exact if_congr t rfl rfl

end FourColor.Augment.Local.Palette
