import MettapediaFourColor.ShoreFootprint
import MettapediaFourColor.LocalPortMomentMass

/-!
# Reading a partial contraction without losing the exterior
-/
namespace FourColor.Augment.Local.Port.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open PhysicalKempeBoundary QuotientDartGeometry SingleClusterQuotient
variable {V U : Type} {G : SimpleGraph V} {q : V → U} {S T : Set V} {x y : V}

open Dual.Moment (erase)

variable {B : U → Set V}

/-- One colour per branch, simultaneously with the complete colouring
of the retained graph. The reference graph G is unchanged on S. -/
def Readout (G : SimpleGraph V) (B : U → Set V) (S : Set V)
    (p : V → Ink) (c : U → Ink) :=
  Vertex.Proper (erase G (· ∉ S)) p ∧
  (∀ ⦃i v⦄, v ∈ B i → p v = c i) ∧
  (∀ ⦃i j⦄, i ≠ j → Meets G (B i) (B j) → c i ≠ c j)

theorem Supply.read [Finite V] (small : Supply G) (conn : G.Connected)
    (b : Branches G B) (out : x ∉ S) (hole : ∀ i, B i ≠ {x})
    (safe : ∀ ⦃i v w⦄, v ∈ S → w ∈ S → v ∈ B i → w ∈ B i → ¬ G.Adj v w) :
    ∃ p c, Readout G B S p c := by
  obtain ⟨c,hc⟩ := small.partial_branches conn b out hole
  let L (v : V) := ∃ i, v ∈ pad B S i
  have yes (v) (a : v ∈ S) : L v := by
    by_cases h : ∃ i, v ∈ B i
    · obtain ⟨i,g⟩ := h
      exact ⟨.inl i,g⟩
    · exact ⟨.inr ⟨v,a,h⟩,rfl⟩
  let p v := if h : L v then c h.choose else 0
  have colour {v i} (h : v ∈ pad B S i) : p v = c i := by
    have e : L v := ⟨i,h⟩
    rw [show p v = c e.choose from dite_eq_left e]
    exact congrArg c ((b.pad S).separate e.choose_spec h)
  refine ⟨p,c ∘ Sum.inl,?_,fun i _ h => colour (i := .inl i) h,
    fun _ _ n m => hc (fun e => n (Sum.inl.inj e)) m⟩
  rintro v w ⟨v',w',e⟩
  have a : v ∈ S := not_not.mp v'
  have r : w ∈ S := not_not.mp w'
  obtain ⟨i,hi⟩ := yes v a
  obtain ⟨j,hj⟩ := yes w r
  rw [colour hi,colour hj]
  refine hc ?_ ⟨v,hi,w,hj,e⟩
  rintro rfl
  cases i with
  | inl i => exact safe a r hi hj e
  | inr z => exact e.ne ((show v = z.val from hi).trans (Eq.symm hj))

variable {T : Type} {K : SimpleGraph U} {f : U → T}

def bundle (B : U → Set V) (f : U → T) (a : T) : Set V :=
  {v | ∃ i, f i = a ∧ v ∈ B i}

theorem Branches.bundle (b : Branches G B) (onto : Function.Surjective f)
    (e : ∀ ⦃i j⦄, K.Adj i j → Meets G (B i) (B j))
    (p : Pieces K f) : Branches G (bundle B f) := by
  constructor
  · intro a
    obtain ⟨i,rfl⟩ := onto a
    obtain ⟨v,g⟩ := b.occupied i
    exact ⟨v,i,rfl,g⟩
  · rintro a t h x y ⟨i,rfl,hx⟩ ⟨j,g,hy⟩ tx
    have along {l v w} (hl : f l = f i) (av : v ∈ B l) (aw : w ∈ B l) :
        t v → t w :=
      b.solid l t (fun _ _ k z => h ⟨l,hl,k⟩ ⟨l,hl,z⟩) av aw
    let r (l) := ∃ w ∈ B l, t w
    have edge : ∀ ⦃l m⦄, f l = f i → f m = f i → K.Adj l m → r l → r m := by
      rintro l m u v k ⟨w,z,tw⟩
      obtain ⟨c,hc,d,hd,cd⟩ := e k
      exact ⟨d,hd,h ⟨l,u,hc⟩ ⟨m,v,hd⟩ cd (along u z hc tw)⟩
    obtain ⟨w,z,tw⟩ := p (f i) r edge (i := i) (j := j) rfl g ⟨x,hx,tx⟩
    exact along g z hy tw
  · rintro _ _ _ ⟨i,rfl,w⟩ ⟨j,rfl,z⟩
    exact congrArg f (b.separate w z)

end
end FourColor.Augment.Local.Port.Region
