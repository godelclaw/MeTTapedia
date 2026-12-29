import MettapediaFourColor.LocalPortFringeFour

/-!
# Colouring the exterior with at most nine remote fives

Each step grows one connected region. When returning, a switch changes
the single existing field before the next vertex is restored.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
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

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

theorem monotone (sub : t ⊆ s) : remote G s ⊆ remote G t := by
  intro i mi
  obtain ⟨all,n,f,b⟩ := Finset.mem_filter.mp mi
  refine Finset.mem_filter.mpr ⟨all,fun l => n (sub l),f,?_⟩
  rintro ⟨j,u⟩
  obtain ⟨z,l⟩ := mem_spokesIn.mp u
  exact b ⟨_,mem_spokesIn.mpr ⟨sub z,l⟩⟩

omit [DecidableEq W] in
theorem contains (R : Data G) (k : Together G s) (sub : s ⊆ Fives G)
    (m : y ∈ s) (e : G.Adj x y) : s ⊆ basin R x := by
  have five (i) (mi : i ∈ s) := (Finset.mem_filter.mp (sub mi)).2
  exact k _ ⟨y,m,(Drawn.five (five y m) e.symm .start).mem⟩
    (fun _ a j b f => (Drawn.five (five j b) f.symm (in_basin.mp a)).mem)

variable (disks : Windows R) (c : G.Preconnected) (balance : Euler G)
include disks geo c balance

theorem exterior (k : Together G t) (n : t.Nonempty) (few : (remote G t).card < 10) :
    ∃ p, Vertex.Proper (erase G (· ∈ t)) p := by
  suffices claim : ∀ j : ℕ, ∀ s : Finset W, t ⊆ s → Together G s →
      Fintype.card W ≤ s.card + j → ∃ p, Vertex.Proper (erase G (· ∈ s)) p from
    claim (Fintype.card W) t (Finset.Subset.refl _) k (by omega)
  intro j
  induction j with
  | zero =>
    intro s _ _ b
    rw [Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ _) (by omega))]
    exact Peel.full.field
  | succ j ih =>
    intro s sub l b
    by_cases h : s = Finset.univ
    · rw [h]; exact Peel.full.field
    obtain ⟨x,m,v⟩ := step geo c balance l (n.mono sub) h sub few
    obtain ⟨out,y,e⟩ := mem.mp m
    obtain ⟨a,u⟩ := mem_spokesIn.mp e
    obtain ⟨p,ok⟩ := ih _ (sub.trans (Finset.subset_insert x s)) (l.attach a u)
      (by rw [Finset.card_insert_of_notMem out]; omega)
    obtain ⟨q,_,h⟩ := restore geo disks m v ok
    exact ⟨q,h⟩

theorem arrive (few : (remote G (basin R x)).card < 10)
    (d : Triple.Atlas R) (cut : SevenCuts R) (stars : StarCuts d.geo) :
    ∃ p, Vertex.Proper (erase G (· = x)) p := by
  obtain ⟨p,h⟩ := exterior geo disks c balance (together R x) ⟨x,Drawn.start.mem⟩ few
  obtain ⟨q,_,u⟩ := deliver d cut stars x p h
  exact ⟨q,fun _ _ e => u ⟨by simpa using e.1,by simpa using e.2.1,e.2.2⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
