import MettapediaFourColor.LocalVertexKempe

/-!
# Exchanging a whole colour class with requests from its stars
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

/-- Edges entirely outside one specified colour must already be proper.
Edges in that class can have arbitrary overlaps. -/
def Ground (G : SimpleGraph W) (p : W → A) (o : A) :=
  ∀ ⦃i j⦄, G.Adj i j → p i = p j → p i = o

/-- Each old site of colour o chooses a new colour. It needs all
neighbours bearing the chosen colour to yield it. -/
def Ask (G : SimpleGraph W) (p : W → A) (o : A) (s : W → A) (u : W) :=
  ∃ i, p i = o ∧ G.Adj i u ∧ s i = p u

/-- This is a walk. Its two intermediate vertices are the two
neighbours which would both need the old colour. -/
def Arc (G : SimpleGraph W) (p : W → A) (o a b : A) (i j : W) :=
  p i = o ∧ p j = o ∧ ∃ u v, G.Adj i u ∧ G.Adj u v ∧ G.Adj v j ∧
    p u = a ∧ p v = b

theorem Arc.turn (e : Arc G p o a b i j) : Arc G p o b a j i := by
  obtain ⟨l,r,u,v,f,g,h,eq,eq'⟩ := e
  exact ⟨r,l,v,u,h.symm,g.symm,f.symm,eq',eq⟩

theorem Arc.diff (ok : Ground G p o) (ha : a ≠ o) (e : Arc G p o a b i j) : a ≠ b := by
  obtain ⟨_,_,u,v,_,f,_,h,k⟩ := e
  exact fun eq => ha (h.symm.trans (ok f (h.trans (eq.trans k.symm))))

structure Offer (G : SimpleGraph W) (p : W → A) (o : A) (s : W → A) : Prop where
  moves : ∀ i, p i = o → s i ≠ o
  apart : ∀ ⦃i j⦄, G.Adj i j → p i = o → p j = o → s i ≠ s j
  clear : ∀ i j, ¬Arc G p o (s i) (s j) i j

/-- The canonical field uses o exactly where a request requires it. -/
def result (G : SimpleGraph W) (p : W → A) (o : A) (s : W → A) (u : W) :=
  if p u = o then s u else if Ask G p o s u then o else p u

/-- A more general witness may move extra neighbours back to o. -/
structure Realizes (G : SimpleGraph W) (p : W → A) (o : A) (s q : W → A) : Prop where
  proper : ∀ ⦃i j⦄, G.Adj i j → q i ≠ q j
  source : ∀ i, p i = o → q i = s i
  spare : ∀ i, p i ≠ o → q i = o ∨ q i = p i

theorem Realizes.demand (r : Realizes G p o s q) (m : ∀ i, p i = o → s i ≠ o)
    (h : Ask G p o s u) : q u = o := by
  obtain ⟨i,f,e,k⟩ := h
  exact (r.spare _ (fun eq => m i f (k.trans eq))).resolve_right
    fun t => r.proper e ((r.source _ f).trans (k.trans t.symm))

theorem Realizes.offer (r : Realizes G p o s q) (m : ∀ i, p i = o → s i ≠ o) :
    Offer G p o s := by
  refine ⟨m,fun i j e l t eq => r.proper e
    ((r.source _ l).trans (eq.trans (r.source _ t).symm)),?_⟩
  rintro i j ⟨l,t,u,v,e,f,g,h,k⟩
  exact r.proper f ((r.demand m ⟨i,l,e,h.symm⟩).trans
    (r.demand m ⟨j,t,g.symm,k.symm⟩).symm)

theorem Offer.separate (r : Offer G p o s) (e : G.Adj i u)
    (hi : p i = o) (hu : p u ≠ o) : s i ≠ result G p o s u := by
  unfold result
  rw [ite_eq_right hu]
  split
  · exact r.moves _ hi
  next h => exact fun eq => h ⟨i,hi,e,eq⟩

theorem Offer.realize (r : Offer G p o s) (ok : Ground G p o) :
    Realizes G p o s (result G p o s) := by
  refine ⟨?_,fun i h => ite_eq_left h,?_⟩
  · intro i j e
    by_cases u : p i = o
    · rw [show result G p o s i = s i from ite_eq_left u]
      by_cases v : p j = o
      · rw [show result G p o s j = s j from ite_eq_left v]
        exact r.apart e u v
      exact r.separate e u v
    by_cases v : p j = o
    · rw [show result G p o s j = s j from ite_eq_left v]
      exact (r.separate e.symm v u).symm
    rw [result,result,ite_eq_right u,ite_eq_right v]
    split <;> split
    · next d f =>
        obtain ⟨x,l,z,h⟩ := d
        obtain ⟨y,t,w,k⟩ := f
        exact (r.clear x y ⟨l,t,i,j,z,e,w.symm,h.symm,k.symm⟩).elim
    · exact Ne.symm v
    · exact u
    · exact fun eq => u (ok e eq)
  · intro i h
    rw [result,ite_eq_right h]
    split
    · exact .inl rfl
    · exact .inr rfl

theorem offer_iff (ok : Ground G p o) (m : ∀ i, p i = o → s i ≠ o) :
    Offer G p o s ↔ ∃ q, Realizes G p o s q :=
  ⟨fun h => ⟨_,h.realize ok⟩,fun ⟨_,r⟩ => r.offer m⟩

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
