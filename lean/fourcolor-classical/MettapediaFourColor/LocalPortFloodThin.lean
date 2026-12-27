import MettapediaFourColor.LocalPortFloodHigh

/-!
# A forest condition on the incidences of high vertices
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {S : Set W} {U Y : Finset W} {a b d v : W}

variable [H.LocallyFinite]

def Shared (H : SimpleGraph W) (X : Finset W) (a i : W) :=
  H.Adj a i ∧ ∃ b ∈ X, b ≠ a ∧ H.Adj i b

/-- In every nonempty selection of high vertices, some member
has at most one neighbour shared with the rest of the selection. -/
def Thin (H : SimpleGraph W) [H.LocallyFinite] :=
  ∀ X : Finset W, X.Nonempty → (∀ a ∈ X, 7 ≤ H.degree a) →
    ∃ a ∈ X, ∀ i j, Shared H X a i → Shared H X a j → i = j

theorem thin_of_order (f : W → ℕ)
    (step : ∀ a, 7 ≤ H.degree a →
      ∀ i j, H.Adj a i → H.Adj a j →
      (∃ b, 7 ≤ H.degree b ∧ b ≠ a ∧ f a ≤ f b ∧ H.Adj i b) →
      (∃ b, 7 ≤ H.degree b ∧ b ≠ a ∧ f a ≤ f b ∧ H.Adj j b) → i = j) :
    Thin H := by
  intro X n high
  obtain ⟨a,m,first⟩ := Finset.exists_min_image X f n
  refine ⟨a,m,?_⟩
  rintro i j ⟨e,b,u,h,g⟩ ⟨r,c,v,t,l⟩
  exact step a (high _ m) i j e r ⟨b,high _ u,h,first _ u,g⟩ ⟨c,high _ v,t,first _ v,l⟩

theorem thin_of_separated (sep : ∀ a b, 7 ≤ H.degree a → 7 ≤ H.degree b →
    ∀ i, H.Adj a i → H.Adj i b → a = b) : Thin H := by
  intro X n high
  obtain ⟨a,m⟩ := n
  refine ⟨a,m,?_⟩
  rintro i j ⟨e,b,u,h,g⟩ _
  exact (h (sep a b (high a m) (high b u) i e g).symm).elim

theorem Thin.clear (thin : Thin H)
    (sites : ∀ a, Pin S Y a → Border H Y a)
    (far : ∀ a ∈ Y, Border H Y a → ∀ b, H.Adj b a → H.degree b ≤ 6) :
    Clear H S Y := by
  rintro ⟨X,n,all⟩
  have large (a) (m : a ∈ X) := (all _ m).2.2.1
  obtain ⟨a,m,only⟩ := thin X n large
  obtain ⟨i,j,h,f,g⟩ := (all _ m).2.2.2
  have step {v} : ExitVia H S Y X a v → Shared H X a v := by
    rintro ⟨r,e,b,l,t,⟨k,d|d⟩|k⟩
    · exact (Nat.not_lt_of_ge (far _ k.1 (sites b k) a d) (large a m)).elim
    · exact (Nat.not_lt_of_ge (far _ r d a e) (large a m)).elim
    exact ⟨e,b,k,t,l⟩
  exact h (only _ _ (step f) (step g))

end Flood

end
end FourColor.Augment.Local.Port.Height
