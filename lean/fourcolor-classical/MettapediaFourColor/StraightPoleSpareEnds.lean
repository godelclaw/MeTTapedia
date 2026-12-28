import MettapediaFourColor.StraightPoleDoubleRun

/-!
# Using each spare end at most once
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

def longBranches (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter (doubleRun G)

variable (h : LastRules R)
include geo h

theorem leaf_or_long (dp : G.degree p = 5) (d : buried G p) :
    (∃ x, leafFor G p x) ∨ doubleRun G p := by
  obtain ⟨a,b,ab,ap,bp,da,db,u,v⟩ := d
  obtain ⟨x,ax,bx,px,dx⟩ := next_pair geo dp ap u ab bp db
  have branch := middle_branch geo dp ab ap bp u v ax bx px dx
  by_cases ia : interiorAt G a x
  · exact .inr ⟨branch,a,b,x,ab,ap,bp,da,db,u,v,ax,bx,px,dx,ia⟩
  by_cases ib : interiorAt G b x
  · exact .inr ⟨branch,b,a,x,ab.symm,bp,ap,db,da,v,u,bx,ax,px,dx,ib⟩
  have twin : twinEnd G x := ⟨a,b,ab,ax,bx,da,db,long_pole geo h da ap ax dp dx px,
    long_pole geo h db bp bx dp dx px,ia,ib⟩
  refine .inl ⟨x,dx,twin,px.symm,?_⟩
  intro y xy dy
  by_contra yp
  rcases next_side geo dx px.symm ax.symm bx.symm xy ap.symm bp.symm ab (Ne.symm yp)
      (by rintro rfl; omega) (by rintro rfl; omega) with ay|by'
  · exact ia ⟨p,y,(Ne.symm yp),ap,ay,px.symm,xy,dp,dy⟩
  exact ib ⟨p,y,(Ne.symm yp),bp,by',px.symm,xy,dp,dy⟩

theorem middle_count :
    (doubleMiddles G).card ≤ (longBranches G).card + (doubleEnds G).card := by
  classical
  let s := doubleMiddles G \ longBranches G
  have get (p) (m : p ∈ s) : ∃ x, leafFor G p x := by
    obtain ⟨b,n⟩ := Finset.mem_sdiff.mp m
    obtain ⟨five,hit⟩ := Finset.mem_filter.mp b
    exact (leaf_or_long geo h (Finset.mem_filter.mp five).2 hit).resolve_right
      (fun r => n (Finset.mem_filter.mpr ⟨five,r⟩))
  let lift (p) := if hp : p ∈ s then (get p hp).choose else p
  have fit (p) (hp : p ∈ s) : leafFor G p (lift p) := by
    rw [show lift p = (get p hp).choose by simp [lift,hp]]
    exact (get p hp).choose_spec
  have bound : s.card ≤ (doubleEnds G).card := by
    apply Finset.card_le_card_of_injOn lift
    · intro p hp
      have j := fit p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.1⟩,j.2.1⟩
    intro p hp q hq eq
    have q5 : G.degree q = 5 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).2
    exact ((fit p hp).2.2.2 q (eq.symm ▸ (fit q hq).2.2.1) q5).symm
  have sub : doubleMiddles G ⊆ longBranches G ∪ s := by
    intro p hp
    by_cases m : p ∈ longBranches G
    · exact Finset.mem_union.mpr (.inl m)
    exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hp,m⟩))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left bound _))

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
