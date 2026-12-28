import MettapediaFourColor.StraightPoleEndLoss

/-!
# Any active neighbour of a low branch lies on its triangle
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

namespace EndCount
open scoped Classical
def active (G : SimpleGraph W) [G.LocallyFinite] := Finset.univ.filter (Continues G)

def low (G : SimpleGraph W) [G.LocallyFinite] := (active G).filter fun p => ¬SeesEight G p

theorem mem_active : p ∈ active G ↔ Continues G p := by simp [active]

theorem mem_low : p ∈ low G ↔ Continues G p ∧ ¬SeesEight G p := by
  simp only [low,Finset.mem_filter,mem_active]

include geo in
theorem branch_stays (h : Guards R) (blocked : ¬SmallMove geo)
    (ps : p ∈ low G) (many : 3 ≤ (atFives G p).card)
    (px : G.Adj p x) (dx : G.degree x = 5)
    (xy : G.Adj x y) (dy : G.degree y = 5) (ne : p ≠ y) : G.Adj p y := by
  obtain ⟨⟨dp,_⟩,seen⟩ := mem_low.mp ps
  obtain ⟨_,d,rfl,word⟩ := branch_shape geo h dp many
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
  exact twig_closed geo blocked d dp fit dx px xy dy ne

include geo in
theorem beside_branch (h : Guards R) (blocked : ¬SmallMove geo)
    (ps : p ∈ low G) (many : 3 ≤ (atFives G p).card)
    (px : G.Adj p x) (cx : Continues G x) : loss G x ≤ 1 := by
  obtain ⟨cp,seen⟩ := mem_low.mp ps
  have two := inFive_core (active G) (branch_leaf geo h blocked)
    (fun _ m => (mem_active.mp m).1) (fun _ m => (mem_active.mp m).2)
    (mem_active.mpr cp) seen
  have xm : x ∈ inFive G (active G) p := Finset.mem_filter.mpr ⟨mem_active.mpr cx,px⟩
  have pm : p ∈ atFives G x := mem_atFives.mpr ⟨px.symm,cp.1⟩
  have every (y) (hy : y ∈ (atFives G x).erase p) : G.Adj p y := by
    obtain ⟨ne,yx⟩ := Finset.mem_erase.mp hy
    obtain ⟨xy,dy⟩ := mem_atFives.mp yx
    exact branch_stays geo h blocked ps many px cx.1 xy dy ne.symm
  have sub : (atFives G x).erase p ⊆ (inFive G (active G) p).erase x := by
    intro y hy
    obtain ⟨xy,dy⟩ := mem_atFives.mp (Finset.mem_erase.mp hy).2
    have py := every y hy
    exact Finset.mem_erase.mpr ⟨xy.ne.symm,Finset.mem_filter.mpr ⟨mem_active.mpr ⟨dy,
      Finset.one_lt_card_iff.mpr ⟨p,x,mem_atFives.mpr ⟨py.symm,cp.1⟩,
      mem_atFives.mpr ⟨xy.symm,cx.1⟩,px.ne⟩⟩,py⟩⟩
  have bound := Finset.card_le_card sub
  have a := Finset.card_erase_add_one pm
  have b := Finset.card_erase_add_one xm
  have := cx.2
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < ((atFives G x).erase p).card by omega)
  exact ((short geo cx.1).2.2 (by omega)).2 ⟨p,pm,y,(Finset.mem_erase.mp hy).2,every y hy⟩


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
