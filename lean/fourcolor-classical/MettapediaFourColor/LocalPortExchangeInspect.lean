import MettapediaFourColor.LocalPortExchangeParts

/-!
# Closure under whole switches, with no histories supplied
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Closure

variable {W : Type} {G : SimpleGraph W} {p q r t : W → Ink} {i j k v : W} {a : Ink}
  {F : SimpleGraph W} {s : List W} {b : List (List W)} {links : List (W × W)}

variable {T : Type} [DecidableEq W] {vs : List W}
  {m : W} {read : T → W → Ink} {fields : List T}

def live (links : List (W × W)) (m : W) (r : W → Ink) (a : Ink) :=
  links.filter fun e => e.1 != m && e.2 != m && decide (r e.1 + r e.2 = a)

def mapOf (G : SimpleGraph W) (links : List (W × W)) :=
  ∀ i j, G.Adj i j ↔ (i, j) ∈ links ∨ (j, i) ∈ links

theorem on_piece (d : mapOf G links) (all : ∀ i, i ∈ vs)
    (part : s ∈ parts vs (live links m r a)) (root : i ∈ s) :
    j ∈ s ↔ (chains (erase G (· = m)) r a).Reachable i j := by
  refine member part all ?_ ?_ root
  · intro x y h
    obtain ⟨⟨hx,hy,e⟩,eq⟩ := h
    rcases (d _ _).mp e with e'|e'
    · exact .inl (List.mem_filter.mpr ⟨e',by simp [hx,hy,eq]⟩)
    exact .inr (List.mem_filter.mpr ⟨e',by simp [hx,hy,add_comm (r y),eq]⟩)
  intro e h
  simp only [live,List.mem_filter,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  exact ⟨⟨h.2.1.1,h.2.1.2,(d _ _).mpr (.inl h.1)⟩,h.2.2⟩

def paint (r : W → Ink) (s : List W) (a : Ink) (i : W) :=
  if i ∈ s then r i + a else r i

def permits (p r : W → Ink) (m : W) (s : List W) :=
  s.all fun i => i != m && decide (r i = p i)

def stored (vs : List W) (read : T → W → Ink) (fields : List T) (t : W → Ink) :=
  fields.any fun k => vs.all fun i => decide (read k i = t i)

def examine (vs : List W) (links : List (W × W)) (m : W) (read : T → W → Ink)
    (fields : List T) (p : W → Ink) (masks : List Ink) : Bool :=
  fields.all fun k => masks.all fun a =>
    (parts vs (live links m (read k) a)).all fun s =>
      !(permits p (read k) m s) || stored vs read fields (paint (read k) s a)

def Inside (read : T → W → Ink) (fields : List T) (r : W → Ink) :=
  ∃ k ∈ fields, r = read k

omit [DecidableEq W] in
theorem reads (h : stored vs read fields r = true) (all : ∀ i, i ∈ vs) :
    Inside read fields r := by
  obtain ⟨k,inb,x⟩ := List.any_eq_true.mp h
  exact ⟨k,inb,funext fun i => (of_decide_eq_true (List.all_eq_true.mp x _ (all i))).symm⟩

theorem stable {masks : List Ink} (d : mapOf G links) (all : ∀ i, i ∈ vs)
    (moves : ∀ a : Ink, a ≠ 0 → a ∈ masks)
    (ok : examine vs links m read fields p masks = true) :
    Invariant (erase G (· = m)) p (fun r => Tracks r m (Inside read fields)) := by
  refine ignore_site ?_
  rintro r a i ⟨k,inside,rfl⟩ nz ne fresh
  obtain ⟨t,member',root⟩ :=
    at_least (links := live links m (read k) a) (all i)
  have path (j) := on_piece (j := j) d all member' root
  have good : permits p (read k) m t = true := by
    refine List.all_eq_true.mpr fun j e => ?_
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
    constructor
    · have h := (path j).mp e
      rw [reachable_iff_reflTransGen] at h
      cases h with
      | refl => exact ne
      | tail _ step => exact step.1.2.1
    by_contra changed
    exact (switch_iff nz).mpr ((path j).mp e) (fresh _ changed)
  have v := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok _ inside) a (moves _ nz)) t member'
  rw [good,Bool.not_true,Bool.false_or] at v
  have same : flip (erase G (· = m)) (read k) a i = paint (read k) t a := by
    ext1 j
    simp only [paint,flip,path j]
  rw [same]
  exact reads v all

end Closure

end
end FourColor.Augment.Local.Port.Vertex.Exchange
