import MettapediaFourColor.LocalPortFloodPassage

/-!
# A deletion with at least two companions
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y X : Finset W} {a b d v i j w : W}

/-- The deletion is in a component with at least three vertices.
The witness only needs two edges. -/
def Deep (H : SimpleGraph W) (U : Finset W) (i : W) :=
  i ∉ U ∧ ∃ j ∉ U, H.Adj i j ∧
    ∃ k ∉ U, k ≠ i ∧ k ≠ j ∧ (H.Adj i k ∨ H.Adj j k)

theorem Deep.move (f : Deep H U i) (e : H.Adj i j) (d : j ∉ U) : Deep H U j := by
  obtain ⟨x,k,y,h,l,z,n,t,u⟩ := f
  refine ⟨d,i,x,e.symm,?_⟩
  by_cases q : k = j
  · subst k
    exact ⟨l,z,t,n,u.symm⟩
  exact ⟨k,y,q,h.ne.symm,.inr h⟩

def Broad (H : SimpleGraph W) (V : Finset W) :=
  ∀ i, i ∉ V → Deep H V i

theorem Broad.next (f : Broad H U) (t : i ∉ U) : Reach H U i := by
  obtain ⟨x,j,y,e,_⟩ := f _ t
  exact ⟨x,j,y,e⟩

theorem Broad.third (f : Broad H U) (t : i ∉ U) (j : W) :
    (∃ k ∉ U, H.Adj i k ∧ k ≠ j) ∨ (∃ k ∉ U, H.Adj j k ∧ k ≠ i) := by
  obtain ⟨_,r,y,e,k,z,x,l,a⟩ := f _ t
  by_cases eq : r = j
  · subst r
    exact a.elim (fun h => .inl ⟨k,z,h,l⟩) (fun h => .inr ⟨k,z,h,x⟩)
  exact .inl ⟨r,y,e,eq⟩

variable [Fintype W]

def bank (H : SimpleGraph W) (U : Finset W) :=
  Finset.univ.filter fun i => ¬Deep H U i

theorem off_bank : i ∉ bank H U ↔ Deep H U i := by simp [bank]

theorem on_bank (m : i ∈ U) : i ∈ bank H U :=
  Classical.byContradiction fun h => (off_bank.mp h).1 m

theorem under_bank (f : H.Adj a i) (m : a ∈ bank H U) (x : i ∉ bank H U) :
    a ∈ U := by
  by_contra y
  exact off_bank.mpr ((off_bank.mp x).move f.symm y) m

theorem broad_bank : Broad H (bank H U) := by
  intro i x
  have t := off_bank.mp x
  obtain ⟨_,j,y,f,k,z,v,w,h⟩ := off_bank.mp x
  have r := t.move f y
  exact ⟨x,j,off_bank.mpr r,f,k,off_bank.mpr
    (h.elim (fun e => t.move e z) (fun e => r.move e z)),v,w,h⟩

theorem bank_subset (sub : U ⊆ Y) (seed : Broad H Y) : bank H U ⊆ Y := by
  intro i m
  by_contra x
  obtain ⟨_,j,y,e,k,z,h⟩ := seed i x
  exact off_bank.mpr (show Deep H U i from
    ⟨mt (@sub i) x,j,mt (@sub j) y,e,k,mt (@sub k) z,h⟩) m

end Flood

end
end FourColor.Augment.Local.Port.Height
