import MettapediaFourColor.StraightBranchSite

/-!
# No two branches claim the same two units
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

open Port.Height.Flood

def owing (G : SimpleGraph W) [G.LocallyFinite] :=
  (centres G).filter fun z => (band G z).Nonempty

def reserved (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter fun h => ∃ z, Site G z h

include geo
theorem unique_site (ok : Clear R) (m : Site G z h) (n : Site G w h) : z = w := by
  obtain ⟨r, row, a, b, x, y⟩ := site_row geo m
  have E := row.edge geo.triangular
  obtain ⟨c, d, e, f, g⟩ := sparse geo m.2.1 row ok a b ⟨z, m.1, x, y⟩
  have key {t} (ht : G.Adj h t) (dt : G.degree t = 5) (k : Tag G t) :
      t = r 0 ∨ t = r 1 := by
    obtain ⟨i, rfl⟩ := row.covers ht
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
    · exact (c dt).elim
    · exact (d dt).elim
    · exact (e dt k).elim
    · exact (f dt).elim
    exact (g dt).elim
  obtain ⟨cw, _, p, q, dp, dq, pq, pw, qw, hp, hq⟩ := n
  have A : Attached G p q := ⟨w, cw, pw, qw⟩
  have both : G.Adj (r 0) w ∧ G.Adj (r 1) w := by
    rcases key hp dp (ok.shape.tag dp dq pq A) with u | u <;>
      rcases key hq dq (ok.shape.tag dq dp pq.symm (flip A)) with v | v <;>
      subst p q <;> first | exact (pq.ne rfl).elim | exact ⟨pw, qw⟩ | exact ⟨qw, pw⟩
  have dh := m.2.1
  have ne : h ≠ z := by
    have := (mem_centre.mp m.1).1
    intro eq
    rw [eq] at dh
    omega
  rcases two_facets geo (E 0) (row.spoke 0).symm (row.spoke 1).symm x y ne
      both.1 both.2 with rfl | eq
  · have := (mem_centre.mp cw).1
    omega
  exact eq.symm

theorem reserve_bound (ok : Clear R) : (owing G).card ≤ (reserved G).card := by
  have supply (z) (e : z ∈ owing G) : ∃ h, Site G z h := by
    obtain ⟨m, x, hx⟩ := Finset.mem_filter.mp e
    exact find_site geo ok.shape m hx
  choose! f hf using supply
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hf z hz).2.1.ge⟩, z, hf z hz⟩
  intro z hz w hw eq
  have t := hf z hz
  rw [eq] at t
  exact unique_site geo ok t (hf w hw)

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
