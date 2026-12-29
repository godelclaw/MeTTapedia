import MettapediaFourColor.StraightRelayClear
import MettapediaFourColor.StraightRelaySides

/-! # Counting gaps and private fives at a large vertex -/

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

def direct (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℕ :=
  if G.degree p = 5 then (if JointAt G p then 5 else 10) else 0

def bill (G : SimpleGraph W) [G.LocallyFinite] (a z : W) :=
  direct G z + load G a z

include geo h
theorem clear_five
    (five : G.degree z = 5) : load G a z = 0 := by
  have n : ¬Takes G a z := by
    rintro ⟨_,f⟩
    have := f.middle
    omega
  simp only [load,due,ite_eq_right n,add_zero]
  by_contra v
  obtain ⟨p,hp,zp⟩ := BareRim.marked (Nat.pos_of_ne_zero v)
  have := bare_hex geo h.cov hp.1 hp.2 zp.symm
  omega

def creditAt (G : SimpleGraph W) [G.LocallyFinite] (z : W) : ℕ :=
  if 7 ≤ G.degree z then 2 else if G.degree z = 5 ∧ JointAt G z then 1 else 0

theorem slot (high : 7 ≤ G.degree a)
    (l : Corner R a x z) (r : Corner R a z y) (ne : x ≠ y) :
    bill G a z + creditAt G z + 2 * side G x z + 2 * side G y z ≤
      2 + 4 * pent G z + 4 * flag G z + sent G a z := by
  have zx : G.Adj z x := (l.rotate R geo.triangular).1.symm
  have zy : G.Adj z y := (r.rotate R geo.triangular).1
  unfold bill
  by_cases f : G.degree z = 5
  · have nx : ¬OpenSide G x z := fun v => v.2.1 f
    have ny : ¬OpenSide G y z := fun v => v.2.1 f
    have b := clear_five geo h (a := a) f
    by_cases j : JointAt G z
    · simp [direct,f,j,pent,b,flag,side,nx,ny,creditAt]
      omega
    have active : Private G z := ⟨f,j⟩
    simp [direct,f,j,pent,b,flag,side,nx,ny,active,creditAt]
  by_cases large : 7 ≤ G.degree z
  · have off : ¬Takes G a z := by
      rintro ⟨_,e⟩
      have := e.middle
      omega
    have nx : ¬OpenSide G x z := fun v => r.1.ne (v.1.sole high large l.1 zx)
    have ny : ¬OpenSide G y z := fun v => r.1.ne (v.1.sole high large r.2.1 zy)
    have bare : BareRim.pay G z = 0 := by
      by_contra v
      obtain ⟨u,hu,zu⟩ := BareRim.marked (Nat.pos_of_ne_zero v)
      exact hu.2 ⟨_,zu.symm,large⟩
    simp [creditAt,large,f,direct,load,due,bare,off,side,flag,nx,ny]
    omega
  have six : G.degree z = 6 := by
    have := geo.minimum_degree z
    omega
  simp only [direct,creditAt,ite_eq_right large,f,false_and,ite_false,add_zero,zero_add]
  by_cases px : OpenSide G x z
  · have no := beside geo h high l.1 zx px.1
    by_cases py : OpenSide G y z
    · have push : Sends G a z := send geo h high r.1 six l.1 r.2.1 zx zy ne px py
      have pay : sent G a z = 2 := ite_eq_left push
      have := side_le (p := x) (x := z) (G := G)
      have := side_le (p := y) (x := z) (G := G)
      omega
    have off : side G y z = 0 := ite_eq_right py
    have := side_le (p := x) (x := z) (G := G)
    omega
  have off : side G x z = 0 := ite_eq_right px
  by_cases py : OpenSide G y z
  · have no := beside geo h high r.2.1 zy py.1
    have := side_le (p := y) (x := z) (G := G)
    omega
  have off' : side G y z = 0 := ite_eq_right py
  have := limit (G := G) (a := a) (z := z)
  omega

theorem upper (high : 7 ≤ G.degree a) :
    (∑ z ∈ G.neighborFinset a, bill G a z) + (∑ z ∈ G.neighborFinset a, creditAt G z) ≤
      2 * G.degree a + 4 * (rim_fives G a).card + (∑ z ∈ G.neighborFinset a, sent G a z) +
        2 * ∑ z ∈ G.neighborFinset a, lost G z := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a, x), e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  let z : Index n → W := petal R d
  have pair (i) : Corner R a (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have read (i : Index n) : bill G a (z i) + creditAt G (z i) +
      2 * side G (z (i-1)) (z i) + 2 * side G (z (i+1)) (z i) ≤
      2 + 4 * pent G (z i) + sent G a (z i) + 2 * side G (z i) (z (i-1)) +
        2 * side G (z i) (z (i+1)) + 2 * lost G (z i) := by
    have l := pair (i-1)
    rw [sub_add_cancel] at l
    have r := pair i
    have ne : z (i-1) ≠ z (i+1) :=
      fun eq => steps i (petal_injective R d geo.cyclic num eq)
    have := slot geo h high l r ne
    have := discounts geo high r.1.symm (l.rotate R geo.triangular).1.symm
      (r.rotate R geo.triangular).1 l.1 r.2.1 ne
    omega
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ => read i
  have back : (∑ i, side G (z (i-1)) (z i)) = ∑ i, side G (z i) (z (i+1)) := by
    simpa using Equiv.sum_comp (Equiv.subRight (1 : Index n)) (fun i => side G (z i) (z (i+1)))
  have forth : (∑ i, side G (z (i+1)) (z i)) = ∑ i, side G (z i) (z (i-1)) := by
    simpa using Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => side G (z i) (z (i-1)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, back, forth] at le
  have count : (rim_fives G a).card = ∑ x ∈ G.neighborFinset a, pent G x := by
    unfold pent rim_fives
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [count]
  change (∑ z ∈ G.neighborFinset d.fst, bill G a z) +
    (∑ z ∈ G.neighborFinset d.fst, creditAt G z) ≤
    2 * G.degree a + 4 * (∑ z ∈ G.neighborFinset d.fst, pent G z) +
      (∑ z ∈ G.neighborFinset d.fst, sent G a z) + 2 * ∑ z ∈ G.neighborFinset d.fst, lost G z
  simp only [sum_petals d num geo.cyclic]
  change (∑ i, bill G a (z i)) + (∑ i, creditAt G (z i)) ≤
    2 * G.degree a + 4 * (∑ i, pent G (z i)) + (∑ i, sent G a (z i)) +
      2 * ∑ i, lost G (z i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
  change G.degree a = n + 5 at num
  omega

end Relay
end
end FourColor.Augment.Local.Straight.Surround
