import MettapediaFourColor.StraightPoleTwigMove

/-!
# In the pentagon graph a branch must have a leaf or see degree at least eight
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

def SeesEight (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ x, G.Adj p x ∧ 8 ≤ G.degree x

open scoped Classical

def LeafAt (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ y ∈ atFives G p, atFives G y = {p}

def Pruned (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ p, G.degree p = 5 → 3 ≤ (atFives G p).card →
    (atFives G p).card = 3 ∧ (SeesEight G p ∨ LeafAt G p)

include geo in
theorem FiveChecks.branch_leaf (h : FiveChecks R) (blocked : ¬SmallMove geo) : Pruned G := by
  intro p five many
  obtain ⟨eq,d,rfl,word⟩ := FiveChecks.branch_shape geo h five many
  refine ⟨eq,?_⟩
  by_cases seen : SeesEight G d.fst
  · exact .inl seen
  have fit (i : Index 0) : G.degree (places R d i) = twig.width i + 4 := by
    have bd : ¬8 ≤ G.degree (places R d i) := fun v => seen ⟨_,petal_adjacent R d _,v⟩
    have read := tier_of (geo.minimum_degree (places R d i))
    have same : twig.width i + 4 = branchTag i := by fin_cases i <;> decide +kernel
    rw [same]
    have w := word i
    unfold branchTag at w ⊢
    split
    · rename_i h
      simp only [h,↓reduceIte] at w
      have := read.2.2.mp w
      omega
    · rename_i h
      simp only [h,↓reduceIte] at w
      exact read.1.mp w
  let y := places R d (0 : Index 0)
  have dy : G.degree y = 5 := fit 0
  have py : G.Adj d.fst y := petal_adjacent R d _
  refine .inr ⟨y, mem_atFives.mpr ⟨py,dy⟩, ?_⟩
  ext t
  rw [mem_atFives, Finset.mem_singleton]
  constructor
  · rintro ⟨yt,dt⟩
    exact of_not_not fun diff => blocked (twig_supplies geo d five fit yt dt diff)
  rintro rfl
  exact ⟨py.symm,five⟩

include geo in
theorem branch_leaf (h : Guards R) (blocked : ¬SmallMove geo) : Pruned G :=
  FiveChecks.branch_leaf geo (h.checks geo) blocked

end
end FourColor.Augment.Local.Straight.Surround
