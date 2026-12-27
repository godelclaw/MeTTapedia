import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasAvoid
import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasTelescope

/-!
# Sensitivity to changing forbidden colours on a boundary
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

def ban (P : Family V) (s : Finset V) (z : V → Colour) : Family V :=
  fun x => P x ∧ ∀ v ∈ s, x v ≠ z v

theorem Free.ban {P : Family V} {s : Finset V} {v : V} (h : Free P v)
    (out : v ∉ s) (z : V → Colour) : Free (ColourBias.ban P s z) v := by
  rintro x y eq ⟨px,ok⟩
  refine ⟨h x y eq px,fun w hw => ?_⟩
  rw [← eq w (by rintro rfl; contradiction)]
  exact ok w hw

variable [Fintype V] {P : Family V} {s : Finset V} {u : V} {w : V → ℝ}

theorem point (hu : u ∈ s) {x z : V → Colour} (same : ∀ v, v ≠ u → x v = z v) :
    mass (ban P s z) = avoid (ban P (s.erase u) x) u (z u) := by
  apply equal
  intro y
  constructor
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy,fun v hv => ?_⟩,h u hu⟩
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    rw [same v ne]
    exact h v mem
  rintro ⟨⟨hy,h⟩,hit⟩
  refine ⟨hy,fun v hv => ?_⟩
  by_cases ne : v = u
  · rwa [ne]
  rw [← same v ne]
  exact h v (mem_erase.mpr ⟨ne,hv⟩)

theorem change (cost : ∀ u ∈ s, 0 ≤ w u)
    (step : ∀ u ∈ s, ∀ z, Bias (w u) (avoid (ban P (s.erase u) z) u))
    (x y : V → Colour) :
    Near (∑ u ∈ s, w u) (mass (ban P s x)) (mass (ban P s y)) := by
  refine telescope_all s (fun z => mass (ban P s z)) w (fun _ => pos _) cost ?_ ?_ x y
  · intro u hu a b eq
    rw [point hu (x := a) (z := a) (fun _ _ => rfl),point hu eq]
    exact step u hu a _ _
  intro a b eq
  apply equal
  intro z
  exact and_congr_right fun _ => forall_congr' fun u =>
    forall_congr' fun mem => by rw [eq u mem]

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
