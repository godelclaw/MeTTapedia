import MettapediaFourColor.LocalPortFloodForest

/-!
# From geometric exposure to one colouring of a whole punctured surface
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W} {x : W}

def Exposed (H : SimpleGraph W) (S : Set W) (Y : Finset W) :=
  ∀ U ⊆ Y, (∀ i ∈ U, i ∉ S → ¬Exits H S U i) → ∀ i, i ∉ Y → ¬OpenAt H S U i

def Inward (H : SimpleGraph W) (Y : Finset W) (x : W) :=
  x ∉ Y ∧ ∃ w ∉ Y, H.Adj x w

variable [H.LocallyFinite]

theorem single_loss (bound : ∀ i ∈ Y, i ∉ S → H.degree i ≤ 6)
    (sub : U ⊆ Y) (hard : ∀ i ∈ U, i ∉ S → ¬Exits H S U i) : Single H S U := by
  intro i m off u v e f a b
  by_contra no
  exact hard i m off (two (bound _ (sub m) off) a e (Ne.symm no) f (.inl b))

/-- The deletion order and all colour changes are produced in the proof.
There is no assumption of colourability on any smaller map. -/
theorem fill (pl : Disks H) (con : H.Connected) (row : Around H) (dual : Twice H)
    (bound : ∀ i ∈ Y, i ∉ S → H.degree i ≤ 6)
    (link : Linked H S) (ind : Apart H S Y)
    (seed : Inward H Y x)
    (back : ∀ a, Pin S Y a → ∃ w, H.Adj a w ∧ Inward H Y w)
    (start : Exposed H S Y) (order : Ranked H S Y) : ∃ p, Holds H S Y p := by
  by_contra no
  obtain ⟨U,sub,_,live,hard⟩ := core pl link
    (fun _ m _ n l r => ind ⟨m,l⟩ ⟨n,r⟩) no
  have up {i} (m : Pin S U i) : Pin S Y i := ⟨sub m.1,m.2⟩
  have apart : Apart H S U := fun _ _ i j => ind (up i) (up j)
  have single := single_loss bound sub hard
  have quiet := start U sub hard
  have inner {i} (r : Inward H Y i) : Reach H U i := by
    obtain ⟨d,w,m,f⟩ := r
    exact ⟨mt (@sub i) d,w,mt (@sub w) m,f⟩
  have entry : Entry H S U := by
    intro a p
    obtain ⟨w,e,m⟩ := back a (up p)
    exact ⟨w,e,inner m,quiet w m.1⟩
  exact obstruction row apart entry single sub quiet
    (first_risk con row dual apart single (inner seed) live) order

end Flood

end
end FourColor.Augment.Local.Port.Height
