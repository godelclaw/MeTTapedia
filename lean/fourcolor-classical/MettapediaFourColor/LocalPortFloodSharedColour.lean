import MettapediaFourColor.LocalPortFloodOneOther

/-!
# Two pins with a common neighbour can share a spare colour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i j o : Fin k} {r s t v w : W} {U Y : Finset W} {S : Set W}


theorem FieldOn.arms (field : FieldOn H Y) (sub : U ⊆ Y)
    (apart : Apart H S U) (x y v : W)
    (pair : ∀ i, AtRisk H S U i → (i = x ∨ i = y) ∧ OneOther H U i v) :
    ∃ p, Holds H S U p := by
  obtain ⟨p,h⟩ := field
  have arm (z : W) : ∃ t, AtRisk H S U z → ∀ i, H.Adj z i → i ∈ U → i = v ∨ i = t := by
    by_cases q : AtRisk H S U z
    · obtain ⟨t,m⟩ := (pair z q).2.represent
      exact ⟨t,fun _ => m⟩
    exact ⟨v,fun m => (q m).elim⟩
  obtain ⟨l,a⟩ := arm x
  obtain ⟨r,b⟩ := arm y
  have spare : ∀ i j k : Ink, ∃ d : Ink, d ≠ i ∧ d ≠ j ∧ d ≠ k := by decide +kernel
  obtain ⟨d,o,f,g⟩ := spare (p v) (p l) (p r)
  have different {i j} (e : H.Adj i j) (m : i ∈ U) (n : j ∈ U) (u : i ∈ S) :
      j ∉ S ∧ d ≠ p j := by
    have off : j ∉ S := fun q => apart ⟨m,u⟩ ⟨n,q⟩ e
    have risk : AtRisk H S U i := ⟨⟨m,u⟩,j,e,n,off⟩
    refine ⟨off,?_⟩
    rcases (pair i risk).1 with rfl|rfl
    · rcases a risk j e n with rfl|rfl <;> assumption
    rcases b risk j e n with rfl|rfl <;> assumption
  refine ⟨fun i => if i ∈ S then d else p i,?_,?_⟩
  · intro i j e m n
    by_cases q : i ∈ S
    · obtain ⟨w,z⟩ := different e m n q
      simpa only [ite_eq_left q,ite_eq_right w] using z
    by_cases t : j ∈ S
    · simpa only [ite_eq_right q,ite_eq_left t] using (different e.symm n m t).2.symm
    simpa only [ite_eq_right q,ite_eq_right t] using h e (sub m) (sub n)
  intro i j m n
  simp only [ite_eq_left m,ite_eq_left n]

end Flood

end
end FourColor.Augment.Local.Port.Height
