import MettapediaFourColor.LocalPortPhaseLayer

/-!
# Exact intermediate sets and budgets

The budget constrains only edges newly made zero. It gives no
discount for moving the original gap. The tests below preserve the
identity of every edge, so they also work with prescribed regions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K M N : SimpleGraph V} {a b : Ink} {f h t : Sym2 V → Ink}
  {x y : V}

def Realise (K : SimpleGraph V) (f : Sym2 V → Ink) (a b : Ink) (Z : Sym2 V → Prop) :=
  ∃ h t, Layer K a f h ∧ Layer K b h t ∧ Sound K t ∧
    ∀ ⦃i j⦄, K.Adj i j → (h s(i, j) = 0 ↔ Z s(i, j))

def Fits (K : SimpleGraph V) (f : Sym2 V → Ink) (a b : Ink) (U : Set (Sym2 V)) :=
  ∃ h t, Layer K a f h ∧ Layer K b h t ∧ Sound K t ∧
    ∀ ⦃i j⦄, K.Adj i j → h s(i, j) = 0 → f s(i, j) ≠ 0 → s(i, j) ∈ U

def overlap (f : Sym2 V → Ink) (a : Ink) (M : SimpleGraph V) :=
  {e | e ∈ M.edgeSet ∧ f e = a}

variable [Fintype V] [DecidableRel K.Adj]

theorem realise_iff (g : Geometry K) (s : Boundary K f 0)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) {Z : Sym2 V → Prop} :
    Realise K f a b Z ↔ ∃ M, Ready K M ∧ ∀ ⦃i j⦄, K.Adj i j →
      (Z s(i, j) ↔ Bit a (f s(i, j)) ∧ M.Adj i j) := by
  constructor
  · rintro ⟨_,_,l,r,w,z⟩
    exact ⟨_,w.ready g na nb d,fun _ _ e =>
      (z e).symm.trans (intermediate na nb d l r w e)⟩
  rintro ⟨M,⟨m,N,n,off⟩,test⟩
  obtain ⟨l,r,w,t⟩ := build g s na nb d m n off
  refine ⟨_,_,l,r,w,?_⟩
  intro i j e
  rw [intermediate na nb d l r w e,t,test e]

theorem fits_iff (g : Geometry K) (s : Boundary K f 0)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) {U : Set (Sym2 V)} :
    Fits K f a b U ↔ ∃ M, Ready K M ∧ overlap f a M ⊆ U := by
  constructor
  · rintro ⟨h,t,l,r,w,z⟩
    have m := w.ready g na nb d
    refine ⟨_,m,?_⟩
    rintro ⟨i,j⟩ ⟨e,eq⟩
    have edge := m.1.sub (show (inkPair K t b).Adj i j from e)
    exact z edge ((intermediate na nb d l r w edge).mpr ⟨.inr eq,e⟩) (eq.trans_ne na)
  rintro ⟨M,⟨m,N,n,off⟩,sub⟩
  obtain ⟨l,r,w,t⟩ := build g s na nb d m n off
  refine ⟨_,_,l,r,w,?_⟩
  intro i j e zero old
  rw [intermediate na nb d l r w e,t] at zero
  exact sub ⟨zero.2,zero.1.resolve_left old⟩

/-- Selection of the first matching fixes the cost. The choice of its
disjoint partner does not change the intermediate field. -/
theorem Ready.use (m : Ready K M) (g : Geometry K) (s : Boundary K f 0)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) :
    Layer K a f (midway M a b f) ∧ (∃ t, Layer K b (midway M a b f) t ∧ Sound K t) ∧
    ∀ ⦃i j⦄, K.Adj i j → (midway M a b f s(i, j) = 0 ↔
      (f s(i, j) = 0 ∧ M.Adj i j) ∨ s(i, j) ∈ overlap f a M) := by
  obtain ⟨m,N,n,off⟩ := m
  obtain ⟨l,r,w,t⟩ := build g s na nb d m n off
  refine ⟨l,⟨_,r,w⟩,?_⟩
  intro i j e
  rw [intermediate na nb d l r w e,t]
  change (_ = 0 ∨ _ = a) ∧ M.Adj i j ↔ _ ∨ (M.Adj i j ∧ _ = a)
  tauto

theorem Fits.gain {U : Set (Sym2 V)} (h : Fits K f a b U) (g : Geometry K) (s : Boundary K f 0)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b)
    {z : V → F2} {D : Finset V} (state : Narrow K z D) : ∃ t, Better K z t := by
  obtain ⟨_,⟨m,_,n,off⟩,_⟩ := (fits_iff g s na nb d).mp h
  exact gain_of_tait g state (duet_finish g m n off)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
