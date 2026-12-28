import MettapediaFourColor.StraightPoleSoleTurn
import MettapediaFourColor.LocalPortTernarySoleReverse
import MettapediaFourColor.LocalPortRimLimit

/-!
# Move across the short link of the first pentagon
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

def SmallMove (geo : WheelGeometricDomain.Data R) : Prop :=
  ∃ (d : G.Dart) (hub : G.degree d.fst = 0+5),
    G.degree d.snd ≤ 6 ∧ ∃ (k : ℕ) (_nz : NeZero k) (L : Layout 0 k), L.Ordered ∧
    (∀ i : Index 0, G.degree (places R d i) = L.width i + 4) ∧
    ∃ i, G.degree (seam R geo d hub (-i)) = 5 ∧ L.ShortVia i

theorem sole_supplies (tip : SoleTurn G) : SmallMove geo := by
  obtain ⟨a,b,p,t,ab,ap,bp,bt,pt,neq,da,db,dt,only⟩ := tip
  have low (z : W) (e : G.Adj a z) (ne : z ≠ b) : G.degree z ≤ 6 :=
    Nat.le_of_not_gt fun high => only ⟨z,b,ne,e,high,ab,db.ge⟩
  have dp : G.degree p = 5 ∨ G.degree p = 6 := by
    have := low p ap bp.ne.symm
    have := geo.minimum_degree p
    omega
  obtain ⟨d,rfl,rfl⟩ := present_five geo ab da
  have hub : G.degree d.fst = 0+5 := da
  have small (i : Index 0) (ne : i ≠ 1) : G.degree (places R d i) ≤ 6 :=
    low _ (petal_adjacent R d _) (fun e => ne (neg_injective (petal_injective R d geo.cyclic hub e)))
  have start : G.degree d.snd ≤ 6 := by
    have h := small 0 (by decide)
    change G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd ≤ 6 at h
    rwa [pow_zero] at h
  refine ⟨d,hub,start,?_⟩
  have choice : p = places R d (0 : Index 0) ∨ p = places R d (2 : Index 0) := by
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic hub ap
    change G.Adj (petal R d (-(1 : Index 0))) (petal R d i) at bp
    rcases (petal_edge_iff R d geo.cyclic hub geo.triangular geo.triangle_facial _ _).mp bp with l|l
    · left
      exact congrArg (petal R d) (show i = -(0 : Index 0) by rw [l]; decide)
    right
    exact congrArg (petal R d) (show i = -(2 : Index 0) by
      exact add_right_cancel (b := 1) (l.symm.trans (by decide)))
  rcases choice with rfl|rfl
  · rcases dp with dp|dp
    · have fit : ∀ i : Index 0, G.degree (petal R d (-i)) ≤ shortSide.width i + 4 := by
        intro i
        fin_cases i <;> first | exact dp.le | exact db.le | exact small _ (by decide)
      obtain ⟨k,inst,L,prof,ord,win⟩ :=
        Layout.shorten geo d shortSide_order 1 shortSide_via fit dp (.inl db)
      exact ⟨k,inst,L,ord,prof,1,outside_five geo d hub 1 pt bt neq dt,win⟩
    · have fit : ∀ i : Index 0, G.degree (petal R d (-i)) ≤ longSide.width i + 4 := by
        intro i
        fin_cases i <;> first | exact dp.le | exact db.le | exact small _ (by decide)
      obtain ⟨k,inst,L,prof,ord,win⟩ :=
        Layout.shorten geo d longSide_order 1 longSide_via fit dp (.inl db)
      exact ⟨k,inst,L,ord,prof,1,outside_five geo d hub 1 pt bt neq dt,win⟩
  rcases dp with dp|dp
  · have fit : ∀ i : Index 0, G.degree (petal R d (-i)) ≤ shortMirror.width i + 4 := by
      intro i
      fin_cases i <;> first | exact dp.le | exact db.le | exact small _ (by decide)
    obtain ⟨k,inst,L,prof,ord,win⟩ :=
      Layout.shorten geo d shortMirror_order 2 shortMirror_via fit db (.inl dp)
    exact ⟨k,inst,L,ord,prof,2,outside_five geo d hub 2 bt pt neq dt,win⟩
  · have fit : ∀ i : Index 0, G.degree (petal R d (-i)) ≤ longSide.width i + 4 := by
      intro i
      fin_cases i <;> first | exact dp.le | exact db.le | exact small _ (by decide)
    obtain ⟨k,inst,L,prof,ord,win⟩ :=
      Layout.shorten geo d longSide_order 2 longSide_back fit db (.inl dp)
    exact ⟨k,inst,L,ord,prof,2,outside_five geo d hub 2 bt pt neq dt,win⟩

end
end FourColor.Augment.Local.Straight.Surround
