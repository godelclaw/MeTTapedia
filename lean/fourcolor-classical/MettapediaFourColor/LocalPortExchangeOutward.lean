import MettapediaFourColor.LocalPortExchangeMinimum

/-!
# Reading a barrier away from both ends of a defect
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

/-- Two single-colour exits. The two respective neighbours are
separated, so the first demand cannot immediately hit the other end. -/
structure Exits (G : SimpleGraph W) (p : W → A) (x y v u : W) (a b : A) : Prop where
  left : G.Adj x v
  right : G.Adj y u
  colour : p v = a
  other : p u = b
  first : ∀ i, G.Adj x i → p i = a → i = v
  last : ∀ i, G.Adj y i → p i = b → i = u
  free : ¬G.Adj v u

def Beyond (p : W → A) (o : A) (x y i : W) :=
  p i = o ∧ i ≠ x ∧ i ≠ y

def Near (G : SimpleGraph W) (p : W → A) (b : A) (v i : W) :=
  ∃ k, G.Adj v k ∧ p k = b ∧ G.Adj k i

def Step (G : SimpleGraph W) (p : W → A) (o c b : A) (x y i j : W) :=
  Beyond p o x y i ∧ Beyond p o x y j ∧ Arc G p o c b i j

/-- Tie two boundary requests together in the exterior. The end
can return to the same exit or approach the opposite exit. -/
def Detour (G : SimpleGraph W) (p : W → A) (o b c : A) (x y v u : W) :=
  ∃ i j, Beyond p o x y i ∧ Near G p b v i ∧
    ReflTransGen (Step G p o c b x y) i j ∧
    (Near G p c v j ∨ Near G p c u j)

theorem Step.pass (e : Step G p o c b x y i j) :
    Pass G p o c b (· = x) i j :=
  ⟨e.1.2.1,e.2.1.2.1,e.2.2⟩

theorem Exits.short (e : Exits G p x y v u a b) :
    ¬Arc G p o a b x y := by
  rintro ⟨_,_,i,j,m,s,t,l,r⟩
  exact e.free ((e.first i m l) ▸ (e.last j t.symm r) ▸ s)

theorem Exits.near (e : Exits G p x y v u a b)
    (d : Fault G p o x y) (m : p i = o) (k : A) :
    Arc G p o a k x i ↔ Near G p k v i := by
  constructor
  · rintro ⟨_,_,l,r,f,g,h,t,w⟩
    exact ⟨r,(e.first _ f t) ▸ g,w,h⟩
  rintro ⟨r,g,w,h⟩
  exact ⟨d.start,m,v,r,e.left,g,h,e.colour,w⟩

theorem Exits.cross (e : Exits G p x y v u a b)
    (d : Fault G p o x y) (m : p j = o) :
    Arc G p o c b j y ↔ Near G p c u j := by
  constructor
  · rintro ⟨_,_,l,r,f,g,h,t,w⟩
    exact ⟨l,(e.last _ h.symm w) ▸ g.symm,t,f.symm⟩
  rintro ⟨l,g,t,f⟩
  exact ⟨m,d.finish,l,u,f.symm,g.symm,e.right.symm,t,e.other⟩

theorem beyond_end (d : Beyond p o x y i) (h : ReflTransGen (Step G p o c b x y) i j) :
    Beyond p o x y j := by
  cases h with
  | refl => exact d
  | tail _ g => exact g.2.1

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
