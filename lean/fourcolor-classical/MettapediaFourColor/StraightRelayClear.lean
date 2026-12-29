import MettapediaFourColor.StraightRelayAccount

/-! # A two-unit arrival always has a clear neighbour -/

namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace Relay

def slack (G : SimpleGraph W) [G.LocallyFinite] (a z : W) : ℕ :=
  if load G a z = 0 then 2 else 0

include geo h
theorem clear (high : 7 ≤ G.degree a) (l : Corner R a x z) (r : Corner R a z y)
    (diff : x ≠ y) (far : ¬G.Adj x y) (full : load G a z = 2) :
    load G a x = 0 ∨ load G a y = 0 := by
  have zx : G.Adj z x := (l.rotate R geo.triangular).1.symm
  have zy : G.Adj z y := (r.rotate R geo.triangular).1
  by_cases t : Takes G a z
  · obtain ⟨_,e⟩ := t
    exact .inl (e.clears geo h zx l.1)
  simp only [load,due,ite_eq_right t,add_zero] at full
  have plain := BareRim.full_clear geo h high l r diff far full
  have clearSide {u} (zu : G.Adj z u) (empty : BareRim.pay G u = 0) :
      load G a u = 0 := by
    have no : ¬Takes G a u := by
      rintro ⟨_,e⟩
      have := e.clears geo h zu.symm r.1
      unfold load at this
      omega
    simp [load,due,no,empty]
  unfold BareRim.room at plain
  by_cases e : BareRim.pay G x = 0
  · exact .inl (clearSide zx e)
  right
  apply clearSide zy
  by_contra v
  simp [e,v] at plain

theorem credit (high : 7 ≤ G.degree a) (left : Corner R a x z) (right : Corner R a z y)
    (diff : x ≠ y) (far : ¬G.Adj x y) :
    3 * load G a z + 2 * slack G a z ≤ 4 + slack G a x + slack G a y := by
  have bound := limit (a := a) (G := G) (z := z)
  by_cases full : load G a z = 2
  · have := clear geo h high left right diff far full
    unfold slack
    split_ifs <;> omega
  unfold slack
  split_ifs <;> omega

theorem quota (high : 7 ≤ G.degree a) :
    3 * (∑ z ∈ G.neighborFinset a, load G a z) ≤ 4 * G.degree a := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a, x), e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  let z : Index n → W := petal R d
  have pair (i) : Corner R a (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have read (i : Index n) : 3 * load G a (z i) + 2 * slack G a (z i) ≤
      4 + slack G a (z (i-1)) + slack G a (z (i+1)) := by
    have l := pair (i-1)
    rw [sub_add_cancel] at l
    apply credit geo h high l (pair i)
    · exact fun eq => steps i (petal_injective R d geo.cyclic num eq)
    intro link
    have edge := petal_edge_iff R d geo.cyclic (n := n) num geo.triangular geo.triangle_facial
    rcases (edge _ _).mp link with v|v
    · rw [sub_add_cancel] at v
      exact (edge i i |>.mpr (.inl v.symm)).ne rfl
    apply not_three (i-1)
    rwa [sub_add_cancel]
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ => read i
  have back : (∑ i, slack G a (z (i-1))) = ∑ i, slack G a (z i) :=
    Equiv.sum_comp (Equiv.subRight (1 : Index n)) (fun i => slack G a (z i))
  have forth : (∑ i, slack G a (z (i+1))) = ∑ i, slack G a (z i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => slack G a (z i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, back, forth] at le
  change 3 * (∑ z ∈ G.neighborFinset d.fst, load G a z) ≤ 4 * G.degree a
  rw [sum_petals d num geo.cyclic]
  change 3 * (∑ i, load G a (z i)) ≤ 4 * G.degree a
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
  change G.degree a = n + 5 at num
  omega

end Relay
end
end FourColor.Augment.Local.Straight.Surround
