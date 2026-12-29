import MettapediaFourColor.LocalPortExchangeOrder

/-!
# Joining whole exchanges without revisiting protected vertices
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q t : W → Ink} {i j r : W} {a : Ink}
  {K : W → Prop}

theorem earlier {z : W → Ink} (π : ReflTransGen (Direct G q K) p z) (m : K i)
    (same : p i = q i) : z i = q i := by
  induction π with
  | refl => exact same
  | @tail j u _ d ih =>
    by_cases h : u i = j i
    · exact h.trans ih
    exact d.2 i m h

theorem Plan.join {L : W → Prop} (α : Plan G p t K) (β : Plan G t q L)
    {M : W → Prop} (small : ∀ i, M i → K i ∧ L i)
    (once : ∀ i, M i → t i = p i ∨ t i = q i) : Plan G p q M := by
  have beforePart {u : W → Ink} (h : ReflTransGen (Direct G t K) p u) :
      ReflTransGen (Direct G q M) p u := by
    induction h with
    | refl => exact .refl
    | @tail s v prev d ih =>
      refine ih.tail ⟨d.1,fun i m diff => ?_⟩
      have k := (small i m).1
      have now := d.2 _ k diff
      rcases once i m with eq|eq
      · exact False.elim (diff (now.trans (earlier prev k eq.symm).symm))
      exact now.trans eq
  have afterPart {u : W → Ink} (h : ReflTransGen (Direct G q L) t u) :
      ReflTransGen (Direct G q M) t u := by
    induction h with
    | refl => exact .refl
    | tail _ d ih => exact ih.tail ⟨d.1,fun i m => d.2 i (small i m).2⟩
  exact (beforePart α).trans (afterPart β)

theorem Plan.keep (α : Plan G p t (fun _ => True)) (β : Plan G t q (fun _ => True))
    (once : ∀ i, t i = p i ∨ t i = q i) : Plan G p q (fun _ => True) :=
  α.join β (fun _ _ => ⟨trivial,trivial⟩) (fun i _ => once i)

def change (p : W → Ink) (S : W → Prop) (a : Ink) (i : W) :=
  if S i then p i + a else p i

def Sealed (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a : Ink) :=
  ∀ ⦃i j⦄, G.Adj i j → S i → ¬ S j → p i + p j ≠ a

variable {S : W → Prop}

theorem changed (h : S i) : change p S a i = p i + a := ite_eq_left h
theorem untouched (h : ¬S i) : change p S a i = p i := ite_eq_right h

theorem Sealed.preserves (clean : Sealed G p S a) {i j : W} (e : G.Adj i j)
    (ok : p i ≠ p j) : change p S a i ≠ change p S a j := by
  have cross {i j} (e : G.Adj i j) (u : S i) (v : ¬S j) :
      change p S a i ≠ change p S a j := by
    rw [changed u,untouched v]
    intro eq
    apply clean e u v
    rw [←eq,←add_assoc,(ink_zero _ _).mpr rfl,zero_add]
  by_cases u : S i
  · by_cases v : S j
    · rw [changed u,changed v,Ne,add_right_cancel_iff]
      exact ok
    exact cross e u v
  by_cases v : S j
  · exact (cross e.symm v u).symm
  rw [untouched u,untouched v]
  exact ok

theorem Sealed.proper (clean : Sealed G p S a) (ok : Proper G p) :
    Proper G (change p S a) := fun _ _ e => clean.preserves e (ok e)

theorem Sealed.plan [Finite W] (clean : Sealed G p S a) (ok : Proper G p) :
    Plan G p (change p S a) (fun _ => True) := by
  apply (plan_iff (clean.proper ok)).mpr
  intro i j w _
  have e := w.2.2.1
  have eq := w.2.2.2
  have u : S i := by
    by_contra v
    exact ok e ((untouched v).symm.trans eq)
  rw [changed u] at eq
  have v : S j := by
    by_contra n
    apply clean e u n
    rw [← eq,←add_assoc,(ink_zero _ _).mpr rfl,zero_add]
  rw [changed v,←eq,add_assoc,(ink_zero _ _).mpr rfl,add_zero]

end
end FourColor.Augment.Local.Port.Vertex.Exchange
