import MettapediaFourColor.LocalPortTurnSource
import MettapediaFourColor.LocalPortFloodPressure

/-!
# Geometric ways to reach the fives

A path of fives can enter a basin through one contact. A sheet of
fives and sixes can enter it through two adjacent vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W]

omit [DecidableEq W] in
theorem fives_of_euler (geo : WheelGeometricDomain.Data R) (balance : Euler G) :
    12 ≤ (Fives G).card := by
  have b (x) : 6 - (G.degree x : ℤ) ≤ if G.degree x = 5 then 1 else 0 := by
    have := geo.minimum_degree x
    split <;> omega
  have v := Finset.sum_le_sum (s := Finset.univ) fun x _ => b x
  have a : ∑ x, (6 - (G.degree x : ℤ)) = 12 := balance
  rw [a] at v
  have q : (12 : ℤ) ≤ (Fives G).card := by simpa [Fives] using v
  exact_mod_cast q

omit [DecidableEq W] in
theorem include_fives (h : Together G (Fives G)) (x5 : G.degree x = 5) (m : Drawn R y x) :
    Fives G ⊆ basin R y := by
  refine h _ ⟨x,by simp [Fives,x5],m.mem⟩ ?_
  intro i mi j mj e
  exact (Drawn.five (Finset.mem_filter.mp mj).2 e.symm (in_basin.mp mi)).mem

theorem ready_of_fives (f : Fives G ⊆ basin R y) : Ready R y := by
  apply reached
  have none : Finset.univ.filter (fun x => G.degree x = 5 ∧ ¬ Drawn R y x) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i m
    obtain ⟨a,g,h⟩ := Finset.mem_filter.mp m
    exact h (in_basin.mp (f (Finset.mem_filter.mpr ⟨a,g⟩)))
  rw [none,Finset.card_empty]
  decide

theorem five_ready (h : Together G (Fives G)) (y5 : G.degree y = 5) : Ready R y :=
  ready_of_fives (include_fives h y5 .start)

theorem at_five (h : Together G (Fives G)) (x5 : G.degree x = 5) (e : G.Adj y x) :
    Ready R y :=
  ready_of_fives (include_fives h x5 (.five x5 e.symm .start))

omit [Fintype W] [DecidableEq W] in
theorem Drawn.pull {a : Finset W} (l : Pull G s a x) (t : ∀ i ∈ a, Drawn R y i) : Drawn R y x := by
  induction l with
  | root m => exact t _ m
  | five d e _ _ f => exact .five d e f
  | six d e b n _ _ _ _ f j => exact .six d e b n f j

theorem sheet_ready (sp : Spanned G s x y) (low : Low G s)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y) (d : G.degree x = 5)
    (few : (remote G s).card < 6) : Ready R y := by
  have f := sp.anchor low mx my xy .start d
  have sub : s ⊆ basin R y := by
    intro i mi
    exact (Drawn.pull (f _ mi) (fun j m => (Finset.mem_singleton.mp m).symm ▸ Drawn.start)).mem
  refine lt_of_le_of_lt (Finset.card_le_card ?_) few
  intro i m
  obtain ⟨u,n,d,z⟩ := Finset.mem_filter.mp m
  refine Finset.mem_filter.mpr ⟨u,fun k => n (sub k),d,?_⟩
  rintro ⟨j,h⟩
  obtain ⟨b,e⟩ := mem_spokesIn.mp h
  exact z ⟨j,mem_spokesIn.mpr ⟨sub b,e⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
