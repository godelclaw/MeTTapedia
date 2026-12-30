import MettapediaFourColor.HexTurnSeparate
import MettapediaFourColor.HexTurnRoutes

/-!
# A planar cut realizes one of the two edits
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V I : Type} {G : SimpleGraph V} {D : V → Prop}
  {l p q : V → F2} {a b : I → Fin 3 → V} {k u : I → Fin 3}
  {M : I → Fin 3 → Prop} {d e : I → Fin 3 → F2} {i : I} {r : Fin 3}

open FourColor.Augment.Local Port.Dual
variable {shape : I → Shape} {S : I → V → Prop}

/-- Only the interiors have to be disjoint. A rim vertex can occur
in arbitrarily many other rims. -/
structure Openings (G : SimpleGraph V) (D : V → Prop) (a b : I → Fin 3 → V)
    (shape : I → Shape) (S : I → V → Prop) : Prop where
  cell : ∀ i, (shape i).cell G D (a i) (b i) (S i)
  cover : ∀ o, D o → ∃ i, S i o
  disjoint : ∀ ⦃i j o⦄, S i o → S j o → i = j

theorem Openings.marked (h : Openings G D a b shape S) {o : V} (m : S i o) : D o :=
  ((h.cell i).incidence.2 _ m).1

theorem Openings.layout (h : Openings G D a b shape S) : Layout G D a b shape := by
  constructor
  · intro w hw
    obtain ⟨i,u⟩ := h.cover w hw
    exact ⟨i,((h.cell i).incidence.2 w u).2⟩
  intro i
  obtain ⟨w,u⟩ := (h.cell i).incidence.1
  exact ⟨w,((h.cell i).incidence.2 w u).2⟩

private theorem LinkAt.invisible {x : Fin 3 → V} {u v : V} {R T : V → Prop}
    (path : LinkAt G x T r u v) (off : ∀ w, T w → ¬ R w)
    (phase : ∀ j, ¬ R (x j) ∧ l (x j) = l u) (same : l v = l u) (quiet : Quiet G R l p) :
    gap (p ∘ x) r = 0 := by
  obtain ⟨a,b,c,d,e⟩ := path
  have y := quiet (phase r).1 (off _ a) c.symm (phase r).2
  have z := quiet (phase (step r)).1 (off _ b) d.symm ((phase _).2.trans same.symm)
  have f : p u = p v :=
    e.elim (congrArg p) (fun j => quiet (off _ a) (off _ b) j same.symm)
  simp only [gap,Function.comp_apply,y,z,f,zmod2_add_self]

/-- Orient each opening according to its current choice. Constant
functions on the resulting two-colour components preserve all the
chosen differences, except possibly at the one opening we remove. -/
theorem Openings.assign (h : Openings G D a b shape S) (alt : Alternates D l a b)
    (allowed : ∀ j, (shape j).permits (k j)) :
    ∃ t, (∀ o, ¬ D o → t o = l o) ∧
      ∀ i f, Quiet G (S i) t f → ∀ j, j ≠ i →
        gap (f ∘ a j) (k j) = 0 ∧ gap (f ∘ b j) (k j) = 0 := by
  classical
  choose x y w z data using fun j => (h.cell j).routes (k j) (allowed j)
  let t (o : V) : F2 := if D o then if ∃ j, o = x j ∨ o = y j then 0 else 1 else l o
  have keep (o) (u : ¬ D o) : t o = l o := by simp only [t,ite_eq_right u]
  refine ⟨t,keep,?_⟩
  intro i f quiet j ne
  obtain ⟨r,s,xw,xz,yw,yz⟩ := data j
  have off (o) (u : S j o) : ¬ S i o := fun e => ne (h.disjoint u e)
  have off' (o) (u : ¬ D o) : ¬ S i o := fun e => u (h.marked e)
  have tx : t (x j) = 0 :=
    (ite_eq_left (h.marked r.1)).trans (ite_eq_left ⟨j,.inl rfl⟩)
  have ty : t (y j) = 0 :=
    (ite_eq_left (h.marked r.2.1)).trans (ite_eq_left ⟨j,.inr rfl⟩)
  have high (o) (u : S j o) (a : x j ≠ o) (b : y j ≠ o) : t o = 1 := by
    have no : ¬ ∃ m, o = x m ∨ o = y m := by
      rintro ⟨m,e|e⟩
      · have : j = m := h.disjoint u (e.symm ▸ (data m).1.1)
        exact a (this.symm ▸ e.symm)
      have : j = m := h.disjoint u (e.symm ▸ (data m).1.2.1)
      exact b (this.symm ▸ e.symm)
    simp only [t,ite_eq_left (h.marked u),ite_eq_right no]
  have tw := high _ s.1 xw yw
  have tz := high _ s.2.1 xz yz
  constructor
  · exact r.invisible off (fun q =>
      ⟨off' _ (alt j q).1, (keep _ (alt j q).1).trans ((alt j q).2.2.1.trans tx.symm)⟩)
      (ty.trans tx.symm) quiet
  exact s.invisible off (fun q =>
    ⟨off' _ (alt j q).2.1, (keep _ (alt j q).2.1).trans ((alt j q).2.2.2.trans tw.symm)⟩)
    (tz.trans tw.symm) quiet

theorem Openings.exchange (h : Openings G D a b shape S) (alt : Alternates D l a b)
    (plane : ∀ i, Divides (removeSites G (S i)) (rim (a i) (b i))) :
    Exchange G D l a b (fun j => (shape j).permits) := by
  intro k ok i r _ ne
  obtain ⟨t,keep,visible⟩ := h.assign alt ok
  have phase (d) : t (a i d) = 0 ∧ t (b i d) = 1 :=
    ⟨(keep _ (alt i d).1).trans (alt i d).2.2.1,
     (keep _ (alt i d).2.1).trans (alt i d).2.2.2⟩
  obtain ⟨f,s,d⟩ := separate _ _ _ (plane i) phase _ _ ne
  have q : Quiet G D l f := fun _ _ a b e r =>
    s (fun z => a (h.marked z)) (fun z => b (h.marked z)) e
      ((keep _ a).trans (r.trans (keep _ b).symm))
  rcases d with d|d
  · exact .inl ⟨f,q,d,fun j v => (visible i f s j v).1⟩
  exact .inr ⟨f,q,d,fun j v => (visible i f s j v).2⟩

end
end FourColor.HexTurn
