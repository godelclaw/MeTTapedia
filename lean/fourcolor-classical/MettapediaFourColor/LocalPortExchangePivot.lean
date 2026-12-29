import MettapediaFourColor.LocalPortExchangeSignal

/-!
# Making the third destination available on a chosen set of stars
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

/-- K is to send its requests to colour a. The other old sites
can use b or c. A walk to one of them with last interior colour b
rules out b there. -/
def Out (G : SimpleGraph W) (p : W → A) (o a b : A) (K : W → Prop) (i : W) :=
  ¬K i ∧ ∃ k, K k ∧ Arc G p o a b k i

/-- Only sites outside K pass the new choice on. -/
def Pass (G : SimpleGraph W) (p : W → A) (o c b : A) (K : W → Prop) (i j : W) :=
  ¬K i ∧ ¬K j ∧ Arc G p o c b i j

def Driven (G : SimpleGraph W) (p : W → A) (o a b c : A) (K : W → Prop) (j : W) :=
  ∃ i, Out G p o a b K i ∧ ReflTransGen (Pass G p o c b K) i j

def Barrier (G : SimpleGraph W) (p : W → A) (o a b c : A) (K : W → Prop) (y : W) :=
  ∃ j, Driven G p o a b c K j ∧ (j = y ∨ Out G p o a c K j)

def Assign (p : W → A) (o a b c : A) (K : W → Prop) (s : W → A) :=
  ∀ i, p i = o → (K i → s i = a) ∧ (¬K i → s i = b ∨ s i = c)

theorem Offer.driven (e : Offer G p o s) (h : Assign p o a b c K s)
    (u : Driven G p o a b c K j) : s j = c := by
  obtain ⟨i,⟨l,k,m,r⟩,path⟩ := u
  induction path with
  | refl => exact ((h i r.2.1).2 l).resolve_left (e.forced r ((h k r.1).1 m))
  | tail _ step ih =>
    exact ((h _ step.2.2.2.1).2 step.2.1).resolve_left (e.forced step.2.2 ih)

theorem Offer.opened (e : Offer G p o s) (h : Assign p o a b c K s)
    (ends : s y = b) (bc : b ≠ c) : ¬Barrier G p o a b c K y := by
  rintro ⟨j,f,rfl|⟨_,i,m,g⟩⟩
  · exact bc (ends.symm.trans (e.driven h f))
  exact e.forced g ((h _ g.1).1 m) (e.driven h f)

def send (G : SimpleGraph W) (p : W → A) (o a b c : A) (K : W → Prop) (i : W) :=
  if K i then a else if Driven G p o a b c K i then c else b

theorem send_assign : Assign p o a b c K (send G p o a b c K) := by
  refine fun i _ => ⟨fun h => ite_eq_left h,fun h => ?_⟩
  rw [send,ite_eq_right h]
  split <;> simp

theorem send_out (miss : ¬Barrier G p o a b c K y) (l : K i) (r : ¬K j) :
    ¬Arc G p o a (send G p o a b c K j) i j := by
  rw [send,ite_eq_right r]
  split
  · next d => exact fun e => miss ⟨j,d,.inr ⟨r,i,l,e⟩⟩
  next d => exact fun e => d ⟨j,⟨r,i,l,e⟩,.refl⟩

theorem send_rest (ok : Ground G p o) (hb : b ≠ o) (hc : c ≠ o)
    (l : ¬K i) (r : ¬K j) :
    ¬Arc G p o (send G p o a b c K i) (send G p o a b c K j) i j := by
  rw [send,send,ite_eq_right l,ite_eq_right r]
  split <;> split
  · exact fun e => e.diff ok hc rfl
  · next u v =>
      obtain ⟨z,t,h⟩ := u
      exact fun e => v ⟨z,t,h.tail ⟨l,r,e⟩⟩
  · next u v =>
      obtain ⟨z,t,h⟩ := v
      exact fun e => u ⟨z,t,h.tail ⟨r,l,e.turn⟩⟩
  exact fun e => e.diff ok hb rfl

theorem send_clear (ok : Ground G p o) (ha : a ≠ o) (hb : b ≠ o) (hc : c ≠ o)
    (miss : ¬Barrier G p o a b c K y) (i j : W) :
    ¬Arc G p o (send G p o a b c K i) (send G p o a b c K j) i j := by
  by_cases l : K i
  · rw [show send G p o a b c K i = a from ite_eq_left l]
    by_cases r : K j
    · rw [show send G p o a b c K j = a from ite_eq_left r]
      exact fun e => e.diff ok ha rfl
    exact send_out miss l r
  by_cases r : K j
  · rw [show send G p o a b c K j = a from ite_eq_left r]
    exact fun e => send_out miss r l e.turn
  exact send_rest ok hb hc l r

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
