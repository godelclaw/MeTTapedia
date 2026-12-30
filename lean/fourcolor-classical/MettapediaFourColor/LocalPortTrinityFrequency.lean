import MettapediaFourColor.LocalPortTrinityField
import MettapediaFourColor.LocalPortTrinityBalance

/-!
# From the closed seven-site measure to the two hexagonal frequencies
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

namespace Rows

open Triangle.Frame (write writes restore)
variable (f : Rows R x y h b t) [Fintype V] [DecidableEq V] [G.LocallyFinite]
  {P : (V → Ink) → Prop} (geo : WheelGeometricDomain.Data R)
  (st : Stable (flat G x y h b) P)
include f geo st

local notation "S" => slice (erase G (· = h)) P
local notation "O" => flat G x y h b
local notation "r" => rim b t
local notation "L" => Triangle.third x y b

/-- Each assignment to the three pentagons is counted once for
each of the 64 possible former labels in the exterior. -/
theorem marginal : (∑ p ∈ slice O P, tally (p ∘ r)) =
    64 * (Six.frequency S L 17 - Six.frequency S L 10) := by
  have norm (p : V → Ink) : p ∘ L = raw (p ∘ r) (p x) (p y) := by
    funext j
    fin_cases j <;> rfl
  change _ = 64 * ((∑ p ∈ S, Six.entry (p ∘ L) 17) - ∑ p ∈ S, Six.entry (p ∘ L) 10)
  rw [← Finset.sum_sub_distrib]
  unfold slice
  rw [Finset.sum_filter,Finset.sum_filter,← writes x y (b 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have step (a c d : Ink) :
      let q := write p x y (b 2) a c d
      (if Vertex.Proper (erase G (· = h)) q ∧ P q then diff (q ∘ L) else 0) =
      if Vertex.Proper O p ∧ P p ∧ base (p ∘ r) a c d then diff (raw (p ∘ r) a c) else 0 := by
    obtain ⟨ok,same,l,m,n⟩ := f.write_out geo p a c d
    dsimp only
    rw [f.read geo,norm,ok,same,l,m,n]
    by_cases good : Vertex.Proper O p
    · simp only [st good (restore x y (b 2) p a c d),good,true_and,and_comm]
    simp [good]
  change _ = ∑ a, ∑ c, ∑ d, if Vertex.Proper (erase G (· = h)) (write p x y (b 2) a c d) ∧
    P (write p x y (b 2) a c d) then diff ((write p x y (b 2) a c d) ∘ L) else 0
  simp only [step]
  split_ifs with hp
  · rw [tally_eq]
    simp only [hp.1,hp.2,true_and]
  by_cases a : Vertex.Proper O p
  · have u : ¬P p := fun s => hp ⟨a,s⟩
    simp [u]
  simp [a]

theorem symmetric (disk : PlanarCuts (erase G (patch x y h b)) (boundary b t))
    (no : ∀ p, P p → ¬Vertex.Proper G p) :
    Six.frequency S L 17 = Six.frequency S L 10 := by
  have d : PlanarCuts O r := by
    rw [turn,flat_eq]
    exact disk.reverse
  have z := balance d st (f.avoid geo st no)
  rw [f.marginal geo st] at z
  omega

end Rows

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
