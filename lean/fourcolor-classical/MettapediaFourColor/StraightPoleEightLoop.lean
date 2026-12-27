import MettapediaFourColor.StraightPoleEighth

/-!
# A surviving obstruction needs a cycle of vertices of degree at least eight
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


/-- A nonempty subgraph of minimum degree two in the graph on
vertices of degree at least eight joined at distance one or two. -/
def EightLoop (G : SimpleGraph W) [G.LocallyFinite] :=
  ∃ X : Finset W, X.Nonempty ∧ ∀ a ∈ X, 8 ≤ G.degree a ∧ TwoOf (CloseTo G X a)

omit [Fintype W] in
theorem no_eight_loop (low : ∀ a, G.degree a ≤ 7) : ¬ EightLoop G := by
  rintro ⟨X,⟨a,m⟩,h⟩
  exact (low a).not_gt (h a m).1

theorem single_unless_loop (row : Around G) (side : Flood.Sides G) (sq : Flood.Square G)
    (free : NoTriangle G) (clear : ¬EightLoop G) (hard : Stalled G ∅ U) :
    Flood.Single G ∅ (bank G U) := by
  classical
  intro i m n j k e f x y
  by_contra off
  let X := Finset.univ.filter (Block G ∅ (bank G U))
  have mem {v} : v ∈ X ↔ Block G ∅ (bank G U) v := by simp [X]
  refine clear ⟨X,⟨i,mem.mpr ⟨m,n,j,k,off,e,f,x,y⟩⟩,?_⟩
  intro a ma
  have t := mem.mp ma
  refine ⟨block_eight row side sq free hard t,?_⟩
  obtain ⟨b,c,l,p,q⟩ := land_twice row side sq broad_bank (Finset.subset_univ _)
    (fun u h => False.elim (h (Finset.mem_univ u))) (fun _ s => False.elim s.2)
    t (t.bank_large hard).2 (fun _ => mem.mpr)
  have land {b} : Landing G ∅ Finset.univ X a b → CloseTo G X a b := by
    rintro ⟨u,⟨h,r⟩|⟨v,_,h,w,d⟩⟩
    · exact ⟨r.resolve_left (fun s => s.2),u,.inl h⟩
    exact ⟨d.resolve_left (fun s => s.1.2),u,.inr ⟨v,h,w⟩⟩
  exact ⟨b,c,l,land p,land q⟩

end
end FourColor.Augment.Local.Straight.Surround
