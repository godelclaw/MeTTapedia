import MettapediaFourColor.LocalPortFloodVicinity
import MettapediaFourColor.LocalPortFloodAccess

/-!
# Simultaneous tests on the intermediate sites and their destinations
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y X : Finset W} {a b d v i j w : W}

/-- Another member in one or two steps. -/
def CloseTo (H : SimpleGraph W) (X : Finset W) (a b : W) :=
  b ∈ X ∧ b ≠ a ∧ (H.Adj a b ∨ ∃ i, H.Adj a i ∧ H.Adj i b)

def TwoOf (P : W → Prop) := ∃ i j, i ≠ j ∧ P i ∧ P j

def CrowdedHigh (H : SimpleGraph W) [H.LocallyFinite] :=
  ∃ X : Finset W, X.Nonempty ∧ ∀ a ∈ X, 7 ≤ H.degree a ∧
    TwoOf (Shared H X a) ∧ TwoOf (CloseTo H X a)

variable [H.LocallyFinite]

theorem Thin.uncrowded (thin : Thin H) : ¬CrowdedHigh H := by
  rintro ⟨X,n,step⟩
  obtain ⟨a,m,one⟩ := thin X n (fun i k => (step i k).1)
  obtain ⟨i,j,h,f,g⟩ := (step a m).2.1
  exact h (one i j f g)

/-- A different sufficient condition. Remove a large vertex with
at most one remaining large vertex within two steps, and repeat. -/
def Loose (H : SimpleGraph W) [H.LocallyFinite] :=
  ∀ X : Finset W, X.Nonempty → (∀ a ∈ X, 7 ≤ H.degree a) →
    ∃ a ∈ X, ∀ b c, CloseTo H X a b → CloseTo H X a c → b = c

theorem Loose.uncrowded (loose : Loose H) : ¬CrowdedHigh H := by
  rintro ⟨X,n,step⟩
  obtain ⟨a,m,one⟩ := loose X n (fun i k => (step i k).1)
  obtain ⟨b,c,h,f,g⟩ := (step a m).2.2
  exact h (one b c f g)

theorem loose_of_order (f : W → ℕ)
    (step : ∀ a, 7 ≤ H.degree a →
      ∀ b c, 7 ≤ H.degree b → 7 ≤ H.degree c → b ≠ a → c ≠ a →
      f a ≤ f b → f a ≤ f c →
      (H.Adj a b ∨ ∃ i, H.Adj a i ∧ H.Adj i b) →
      (H.Adj a c ∨ ∃ i, H.Adj a i ∧ H.Adj i c) → b = c) : Loose H := by
  intro X n high
  obtain ⟨a,m,first⟩ := Finset.exists_min_image X f n
  refine ⟨a,m,?_⟩
  rintro b c ⟨u,h,g⟩ ⟨v,t,l⟩
  exact step a (high _ m) b c (high _ u) (high _ v) h t (first _ u) (first _ v) g l

theorem loose_of_pair (i j : W) (all : ∀ a, 7 ≤ H.degree a → a = i ∨ a = j) :
    Loose H := by
  apply loose_of_order (fun _ => 0)
  intro a u b c v w ba ca _ _ _ _
  rcases all a u with rfl|rfl
  · exact ((all b v).resolve_left ba).trans ((all c w).resolve_left ca).symm
  exact ((all b v).resolve_right ba).trans ((all c w).resolve_right ca).symm

end Flood

end
end FourColor.Augment.Local.Port.Height
