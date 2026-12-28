import MettapediaFourColor.StraightPoleFringe

/-!
# A clique cannot separate the interior of a hole
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood Port.Height Port.Wheel Port.Dual Port

variable [Fintype W] {U : Finset W} {a b c d i j : W}


/-- Skip all the other frontier vertices in the link of i. A walk from
a deeper vertex to a surviving one must first cross this same frontier. -/
theorem fringe_step (surf : Surface G) (side : Flood.Sides G)
    (hard : Stalled G ∅ U) (low : ∀ a, G.degree a ≤ 7) (few : (LargeFaces G).card ≤ 3)
    (h : Fringe G U i) (ij : G.Adj i j) (nj : j ∉ bank G U) : Fringe G U j := by
  classical
  by_contra no
  obtain ⟨b,t,_⟩ := other_corner surf hard low h (.inr rfl)
  obtain ⟨a,na,ia,ba⟩ := t.2.2
  have fa : Fringe G U a := ⟨na,b,t.1,ba.symm⟩
  let T := Finset.univ.filter (Fringe G U)
  have cut := skip_all surf.around side ia T
    (fun x mx n => fringe_clique surf hard low few fa (Finset.mem_filter.mp mx).2 n.symm)
  have off (x) (l : ¬ Fringe G U x) : x ∉ insert a (T : Set W) := by
    rintro (rfl | m)
    · exact l fa
    exact l (Finset.mem_filter.mp m).2
  have live : ¬Fringe G U b := fun u => u.1 t.1
  apply show j ∈ bank G U → False from nj
  refine cut (fun x => x ∈ bank G U) ?_ b j t.2.1 ij (off b live) (off j no) t.1
  intro x y _ _ _ away xy mx
  by_contra ny
  exact away (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ny,x,mx,xy.symm⟩))

theorem all_fringe (surf : Surface G) (side : Flood.Sides G)
    (hard : Stalled G ∅ U) (low : ∀ a, G.degree a ≤ 7) (few : (LargeFaces G).card ≤ 3)
    (live : U.Nonempty) (ni : i ∉ bank G U) : Fringe G U i := by
  obtain ⟨b,m⟩ := live
  have walk := surf.connected b i
  rw [reachable_iff_reflTransGen] at walk
  suffices i ∈ bank G U ∨ Fringe G U i from this.resolve_left ni
  clear ni
  induction walk with
  | refl => exact .inl (on_bank m)
  | @tail x y _ e ih =>
    by_cases h : y ∈ bank G U
    · exact .inl h
    right
    rcases ih with k|k
    · exact ⟨h,x,k,e.symm⟩
    exact fringe_step surf side hard low few k e h

end
end FourColor.Augment.Local.Straight.Surround
