import MettapediaFourColor.StraightBranchBase

/-!
# The two wings, the branch and its third pentagon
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

/-- The properties used to read the same pattern in either orientation. -/
structure Shape (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  clean : RegularAtTriangles G
  tag : ∀ ⦃p x⦄, G.degree p = 5 → G.degree x = 5 → G.Adj p x → Attached G p x → Tag G p

include geo in
theorem shape (guard : Guards R) (blocked : ¬SmallMove geo)
    (clean : RegularAtTriangles G) : Shape G := by
  refine ⟨clean, ?_⟩
  rintro p x dp dx px ⟨z, cz, pz, xz⟩
  exact wing geo guard blocked (clean _ (mem_centre.mp cz).1
    ⟨p, x, pz.symm, xz.symm, px, dp, dx⟩) cz px pz xz dp dx

theorem blade_high (ok : Shape G) (dp : G.degree p = 5)
    (dx : G.degree x = 5) (dz : G.degree z = 5) (t : Tag G p) (e : G.Adj p x)
    (f : G.Adj p z) (n : G.Adj x z) (pv : G.Adj p v) (a : v ≠ x) (b : v ≠ z) :
    G.degree v = 7 := by
  apply (ok.clean p dp t.1 v pv).resolve_left
  intro dv
  exact (third e f dx dz n.ne t.2 pv dv).elim a b

theorem middle_five (cz : z ∈ centres G) (rz : RimAt R z ![p, i, w, j, q])
    (di : G.degree i = 7) (dj : G.degree j = 7) : G.degree w = 5 := by
  by_contra off
  have xs : atFives G z ⊆ {p, q} := by
    intro x hx
    obtain ⟨zx, dx⟩ := mem_atFives.mp hx
    obtain ⟨n, rfl⟩ := rz.covers zx
    fin_cases n <;> simp at dx ⊢ <;> omega
  have c := (Finset.card_le_card xs).trans
    ((Finset.card_insert_le _ _).trans (show ({q} : Finset W).card + 1 ≤ 2 by simp))
  have := (mem_centre.mp cz).2
  omega

include geo

set_option maxHeartbeats 1000000 in
-- Identify the shared triangle and all four external sevens in the same stars.
theorem rows (ok : Shape G) (dh : G.degree h = 7)
    (dp : G.degree p = 5) (dq : G.degree q = 5) (hit : Attached G p q)
    (left : Corner R h p e) (near : Corner R h q p) (right : Corner R h a q) :
    ∃ i j z w k l, RimAt R p ![h, e, i, z, q] ∧ RimAt R q ![h, p, z, j, a] ∧
      RimAt R z ![p, i, w, j, q] ∧ RimAt R w ![z, i, k, l, j] ∧
      G.degree z = 5 ∧ G.degree w = 5 ∧ G.degree e = 7 ∧ G.degree i = 7 ∧
      G.degree j = 7 ∧ G.degree a = 7 := by
  obtain ⟨i, j, z, rp, rq, dz⟩ :=
    pairRows geo dh dp dq (attached_bump hit) left near right
  obtain ⟨w, rz⟩ := onRight geo dz rp (rq.order 2)
  have pq : G.Adj p q := rp.spoke 4
  have pz : G.Adj p z := rp.spoke 3
  have qz : G.Adj q z := rq.spoke 2
  have cz : z ∈ centres G := by
    obtain ⟨x, cx, px, qx⟩ := hit
    have ne : h ≠ z := fun e => by rw [e] at dh; omega
    rcases two_facets geo pq (rp.spoke 0) (rq.spoke 0) pz qz ne px qx with rfl | rfl
    · have := (mem_centre.mp cx).1
      omega
    exact cx
  have L {v} := blade_high (v := v) ok dp dq dz (ok.tag dp dq pq hit) pq pz qz
  have R' {v} := blade_high (v := v) ok dq dp dz (ok.tag dq dp pq.symm (flip hit)) pq.symm qz pz
  have di := L (rp.spoke 2) (rp.dist.ne (by decide : (2 : Fin 5) ≠ 4))
    (rp.dist.ne (by decide : (2 : Fin 5) ≠ 3))
  have dj := R' (rq.spoke 3) (rq.dist.ne (by decide : (3 : Fin 5) ≠ 1))
    (rq.dist.ne (by decide : (3 : Fin 5) ≠ 2))
  have dw := middle_five cz rz di dj
  obtain ⟨k, l, rw⟩ := spoke geo dw (rz.order 1) (rz.order 2)
  exact ⟨i, j, z, w, k, l, rp, rq, rz, rw, dz, dw,
    L (rp.spoke 1) (rp.dist.ne (by decide : (1 : Fin 5) ≠ 4))
      (rp.dist.ne (by decide : (1 : Fin 5) ≠ 3)), di, dj,
    R' (rq.spoke 4) (rq.dist.ne (by decide : (4 : Fin 5) ≠ 1))
      (rq.dist.ne (by decide : (4 : Fin 5) ≠ 2))⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
