import MettapediaFourColor.StraightPoleOpenField

/-!
# A shared bare request opens a hexagon at its large neighbour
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

variable {c d u : W}

open Port.Wheel Parallel.Ternary

include geo in
theorem common_opens (cov : Covered G) (closed : NoOpen R) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (ay : G.Adj a y) (az : G.Adj a z)
    (yp : G.Adj y p) (yz : G.Adj y z) (dp : G.degree p = 5)
    (dy : G.degree y = 6) (dz : G.degree z = 6)
    (low : ∀ r, G.Adj y r → a ≠ r → G.degree r ≤ 6)
    (hb : BareFive G b) (yb : G.Adj y b) (zb : G.Adj z b) : False := by
  obtain ⟨e,he,last⟩ := expose (R := R) (n := 1) ay
  have deg : G.degree e.fst = 1+5 := by rw [he,dy]
  let f (i : Index 1) := petal R e (-i)
  have f5 : f 5 = a := last
  have near (i) : G.Adj y (f i) := by rw [← he]; exact petal_adjacent R e _
  have inj : Function.Injective f :=
    fun _ _ h => neg_injective (petal_injective R e geo.cyclic (n := 1) deg h)
  have link (i j) (h : -j = -i + 1 ∨ -i = -j + 1) : G.Adj (f i) (f j) :=
    (petal_edge_iff R e geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr h
  have x0 : G.Adj a (f 0) := f5 ▸ link 5 0 (by decide)
  have x4 : G.Adj a (f 4) := f5 ▸ link 5 4 (by decide)
  have small (i : Index 1) (h : i ≠ 5) : G.degree (f i) ≤ 6 :=
    low _ (near i) fun u => h (inj (u.symm.trans f5.symm))
  have side (i : Index 1) (h : i ≠ 5) : G.degree (f i) = 5 ∨ G.degree (f i) = 6 := by
    have := small i h
    have := geo.minimum_degree (f i)
    omega
  have nz : p ≠ z := by rintro rfl; omega
  have diff : f 4 ≠ f 0 := inj.ne (by decide)
  have db := hb.1
  have ba : b ≠ a := by rintro rfl; omega
  apply closed e deg (small 0 (by decide))
  apply cornerSix_open
  change cornerSix (fun i => G.degree (f i))
  simp only [cornerSix]
  by_cases eq : f 0 = p
  · have eq' : f 4 = z :=
      sides geo ay ap yp x4 (near _) az yz (eq ▸ diff) nz.symm
    have ob : f 3 = b :=
      sides geo yz ay.symm az.symm (near _) (eq' ▸ link 4 3 (by decide)) yb zb
        (fun h => (by decide : (3 : Index 1) ≠ 5) (inj (h.trans f5.symm))) ba
    have six := bare_hex geo cov db hb.2 (ob ▸ link 3 2 (by decide))
    rcases side 1 (by decide) with h|h
    · exact .inr (.inl ⟨by rw [eq,dp],h,six,by rw [ob,db],by rw [eq',dz]⟩)
    exact .inl ⟨by rw [eq,dp],h,six,by rw [ob,db],by rw [eq',dz]⟩
  have eq0 := sides geo ay ap yp x0 (near _) az yz eq nz.symm
  have eq4 : f 4 = p :=
    sides geo ay az yz x4 (near _) ap yp (eq0 ▸ diff) nz
  have ob : f 1 = b :=
    sides geo yz ay.symm az.symm (near _) (eq0 ▸ link 0 1 (by decide)) yb zb
      (fun h => (by decide : (1 : Index 1) ≠ 5) (inj (h.trans f5.symm))) ba
  have six := bare_hex geo cov db hb.2 (ob ▸ link 1 2 (by decide))
  rcases side 3 (by decide) with h|h
  · exact .inr (.inr (.inr ⟨by rw [eq0,dz],by rw [ob,db],six,h,by rw [eq4,dp]⟩))
  exact .inr (.inr (.inl ⟨by rw [eq0,dz],by rw [ob,db],six,h,by rw [eq4,dp]⟩))

end
end FourColor.Augment.Local.Straight.Surround
