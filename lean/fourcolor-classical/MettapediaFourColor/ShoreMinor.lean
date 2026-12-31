import MettapediaFourColor.ShoreBranches
import MettapediaFourColor.LocalVertexKempe

/-!
# Every minor with fewer vertices inherits a complete colouring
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

variable {B : U → Set V}

def Meets (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

theorem Meets.flip (h : Meets G S T) : Meets G T S := by
  obtain ⟨i,u,j,v,e⟩ := h
  exact ⟨j,v,i,u,e.symm⟩

theorem Solid.combine (s : Solid G S) (t : Solid G T) (h : Meets G S T) :
    Solid G (S ∪ T) := by
  obtain ⟨_,u,_,v,e⟩ := h
  exact s.union t u v e

variable [Finite V]

theorem Supply.branches (small : Supply G) (conn : G.Connected)
    (b : Branches G B) (strict : Nat.card U < Nat.card V) :
    ∃ c : U → Ink, ∀ ⦃i j⦄, i ≠ j → Meets G (B i) (B j) → c i ≠ c j := by
  cases isEmpty_or_nonempty U with
  | inl h => exact ⟨fun _ => 0,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨q,u,f⟩ := b.cover conn
    have finite : Finite U := Finite.of_surjective q fun i => by
      obtain ⟨x,hx⟩ := b.occupied i
      exact ⟨x,f hx⟩
    obtain ⟨p,hp⟩ := small.contracts conn u fun k =>
      (Nat.not_le.mpr strict) (Nat.card_le_card_of_injective q k)
    choose v hv using b.occupied
    refine ⟨fun i => p (v i),?_⟩
    rintro i j d ⟨x,hx,y,hy,e⟩ eq
    exact d ((f hx).symm.trans (((hp e).mp
      ((hp.same u ((f hx).trans (f (hv i)).symm)).trans
        (eq.trans (hp.same u ((f (hv j)).trans (f hy).symm))))).trans (f hy)))

/-- The drawing of a minor need not be supplied. The branch model may
omit vertices, ignore surplus edges and use separating connected sets. -/
def MinorSupply (G : SimpleGraph V) : Prop :=
  ∀ {I : Type} (H : SimpleGraph I) (C : I → Set V), Branches G C →
    Nat.card I < Nat.card V →
    (∀ ⦃i j⦄, H.Adj i j → Meets G (C i) (C j)) →
    ∃ c, Vertex.Proper H c

theorem Supply.minors (small : Supply G) (conn : G.Connected) :
    MinorSupply G := by
  intro I H C b n edges
  obtain ⟨p,hp⟩ := small.branches conn b n
  exact ⟨p,fun _ _ e => hp e.ne (edges e)⟩

open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion

theorem minorSupply {α : Type} [Fintype α] [DecidableEq α] (A : Hypermap α)
    (m : A.MinimalCounterExample) (pt : α) : MinorSupply (dualGraph A m pt) :=
  Supply.minors (supply A m pt)
    (EvenWheelExteriorConnected.ambient_connected (original A m pt) (native A m pt))

end
end FourColor.Augment.Local.Port.Region
