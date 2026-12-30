import MettapediaFourColor.LocalPortHalfSeed
import MettapediaFourColor.LocalPortHalfBalance
import MettapediaFourColor.LocalPortSlopeSix
/-!
# Equal frequencies at the second hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}


open Half
namespace Rows
open Triangle.Frame (write writes restore)
variable (f : Rows R x y h b r s) [Fintype V] [DecidableEq V] [G.LocallyFinite]
  {P : (V → Ink) → Prop} (geo : WheelGeometricDomain.Data R)
  (st : Stable (flat G x y h b) P)
include f geo st

local notation "J" => b 4
local notation "S" => slice (erase G (· = J)) P
local notation "O" => flat G x y h b
local notation "T" => rim b r s
local notation "L" => other y h b r s

/-- Each assignment to x, y, h is counted once for each of the 64
possible former labels in the exterior. -/
theorem marginal : (∑ p ∈ slice O P, tally (p ∘ T)) =
    64 * (Six.frequency S L 9 - Six.frequency S L 17) := by
  have norm (p : V → Ink) : p ∘ L = far (p ∘ T) (p y) (p h) := by
    funext j
    fin_cases j <;> rfl
  change _ = 64 * ((∑ p ∈ S, Six.entry (p ∘ L) 9) - ∑ p ∈ S, Six.entry (p ∘ L) 17)
  rw [← Finset.sum_sub_distrib]
  unfold slice
  rw [Finset.sum_filter, Finset.sum_filter, ← writes x y h]
  refine Finset.sum_congr rfl fun p _ => ?_
  have step (a c d : Ink) :
      let q := write p x y h a c d
      (if Vertex.Proper (erase G (· = J)) q ∧ P q then diff (q ∘ L) else 0) =
      if Vertex.Proper O p ∧ P p ∧ exceptJ (p ∘ T) a c d then diff (far (p ∘ T) c d) else 0 := by
    obtain ⟨ok, same, l, m, n⟩ := f.write_out geo p a c d
    dsimp only
    rw [f.readJ geo, norm, ok, same, l, m, n]
    by_cases good : Vertex.Proper O p
    · simp only [st good (restore (G := erase G (· = J)) x y h p a c d), good, true_and]
      exact if_congr and_comm rfl rfl
    simp [good]
  change _ = ∑ a, ∑ c, ∑ d, if Vertex.Proper (erase G (· = J)) (write p x y h a c d) ∧
    P (write p x y h a c d) then diff ((write p x y h a c d) ∘ L) else 0
  simp only [step]
  split_ifs with hp
  · rw [tally_eq]
    simp only [hp.1, hp.2, true_and]
  by_cases a : Vertex.Proper O p
  · have u : ¬P p := fun s => hp ⟨a, s⟩
    simp [u]
  simp [a]


variable (disk : PlanarCuts (flat G x y h b) (rim b r s))
include disk

theorem absent {a c : ℤ}
    (prior : Vertex.Tally.Blink.SplitCounts G x y h b P a c) :
    Unseen (weight disk st) := by
  intro w pos a' c' j side i ij pat
  change 0 < visits O P T w at pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp pos
  obtain ⟨mem, rfl⟩ := Finset.mem_filter.mp hp
  obtain ⟨ready, read⟩ := f.restore_near geo st p mem side
  let q := write p x y J a' c' j
  let Q := slice (erase G (· = h)) P
  let H := Triangle.third x y b
  have high : 0 < Six.entry (q ∘ H) i := by
    change q ∘ H = _ at read
    rw [read, Six.entry, ite_eq_left pat]
    decide
  have low : 0 < Six.frequency Q H i :=
    lt_of_lt_of_le high (Finset.single_le_sum (f := fun z => Six.entry (z ∘ H) i)
      (fun z _ => by unfold Six.entry; split <;> decide) ready)
  rcases ij with rfl|rfl
  · exact low.ne (congrFun prior.rim 2).symm
  exact low.ne (congrFun prior.rim 5).symm

theorem equal_slots {a c : ℤ}
    (prior : Vertex.Tally.Blink.SplitCounts G x y h b P a c)
    (no : ∀ p, P p → ¬Vertex.Proper G p) (alt : Six.frequency S L 2 = 0) :
    Six.frequency S L 9 = Six.frequency S L 17 := by
  have quiet : Quiet (weight disk st) :=
    ⟨(invariant disk st).uniform, f.avoid geo st disk no, f.absent geo st disk prior,
     fun p => ((f.seen geo st disk 2).mp p).ne alt.symm⟩
  have t := Half.balance disk st quiet
  rw [f.marginal geo st] at t
  omega

end Rows
end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
