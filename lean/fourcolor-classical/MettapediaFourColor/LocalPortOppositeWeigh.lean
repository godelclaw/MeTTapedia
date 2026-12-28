import MettapediaFourColor.LocalPortOppositeWords

/-!
# Equal opening counts from a signed reflection identity

Reflection through the middle five and the opposite rim edge swaps
the two exits. There need be no such symmetry in the exterior graph.
On an eight-site word with no immediate escape, the difference between
the two counts is a sum of signed tests minus their reflections, divided
by four. Each test cancels on the same closed set of actual exterior
colourings by switching a separated component.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def tests : Law 8 := [
  (4, ⟨![true,false,true,false,true,false,true,false], 0,1,2,7, 0⟩),
  (-1, ⟨![true,false,true,false,true,false,true,false], 0,1,4,7, 0⟩),
  (3, ⟨![true,false,true,false,true,false,true,false], 0,5,6,7, 5⟩),
  (1, ⟨![true,false,true,false,true,false,true,false], 1,4,5,6, 4⟩),
  (-6, ⟨![true,false,true,false,true,true,false,false], 0,1,4,6, 0⟩),
  (-4, ⟨![true,true,true,true,false,true,false,true], 4,5,6,7, 3⟩),
  (2, ⟨![true,false,true,false,false,true,false,false], 0,1,2,3, 0⟩),
  (10, ⟨![true,false,true,false,false,true,false,false], 0,1,2,6, 0⟩),
  (-6, ⟨![true,false,true,false,false,true,false,false], 0,1,5,6, 0⟩),
  (-2, ⟨![true,false,true,false,false,true,false,false], 2,3,5,6, 2⟩),
  (10, ⟨![true,false,true,false,false,true,true,false], 0,1,5,7, 0⟩),
  (12, ⟨![true,false,true,false,false,true,true,false], 0,3,5,7, 4⟩),
  (-14, ⟨![true,false,true,false,false,true,true,false], 1,2,3,5, 1⟩),
  (-10, ⟨![true,false,true,false,false,false,true,false], 0,1,2,3, 0⟩),
  (2, ⟨![true,false,true,false,false,false,true,false], 0,1,2,7, 0⟩),
  (-6, ⟨![true,false,true,false,false,false,true,false], 0,1,6,7, 0⟩),
  (-2, ⟨![true,false,true,false,false,false,true,false], 2,3,6,7, 2⟩),
  (1, ⟨![true,false,true,true,true,false,true,false], 0,1,2,5, 0⟩),
  (-25, ⟨![true,false,true,true,true,false,true,false], 0,1,2,7, 0⟩),
  (1, ⟨![true,false,true,true,true,false,true,false], 0,1,6,7, 0⟩),
  (-6, ⟨![true,false,true,true,true,false,true,false], 0,5,6,7, 5⟩),
  (-19, ⟨![true,false,true,true,true,false,true,false], 1,2,5,6, 1⟩),
  (40, ⟨![true,true,true,false,true,false,false,true], 3,4,5,7, 2⟩),
  (-28, ⟨![true,false,true,true,true,true,false,false], 0,1,2,6, 0⟩),
  (12, ⟨![true,false,true,true,false,true,true,false], 0,1,5,7, 0⟩),
  (-12, ⟨![true,false,true,true,false,true,true,false], 0,4,5,7, 4⟩),
  (12, ⟨![true,false,true,true,false,true,true,false], 2,4,5,7, 3⟩),
  (-4, ⟨![true,false,true,true,false,true,false,false], 0,1,2,6, 0⟩),
  (12, ⟨![true,false,true,true,false,true,false,false], 0,4,5,6, 4⟩),
  (-4, ⟨![true,false,true,true,false,false,true,false], 0,1,2,4, 0⟩),
  (12, ⟨![true,false,true,true,false,false,true,false], 0,4,6,7, 5⟩),
  (-8, ⟨![true,true,true,false,false,true,false,true], 3,5,6,7, 2⟩),
  (2, ⟨![true,false,false,true,false,true,false,false], 0,1,5,6, 0⟩),
  (-4, ⟨![true,false,false,true,false,true,false,false], 0,4,5,6, 4⟩),
  (2, ⟨![true,false,false,true,false,true,false,false], 1,3,4,5, 2⟩),
  (-4, ⟨![true,false,false,true,false,true,false,false], 3,4,5,6, 3⟩),
  (-4, ⟨![true,false,false,false,true,false,true,false], 0,1,4,5, 0⟩),
  (-6, ⟨![true,false,false,false,true,false,true,false], 0,1,4,7, 0⟩),
  (-4, ⟨![true,false,false,false,true,false,true,false], 0,1,6,7, 0⟩),
  (-10, ⟨![true,false,false,false,true,false,true,false], 0,5,6,7, 5⟩),
  (4, ⟨![true,false,false,false,true,true,false,false], 0,1,4,6, 0⟩),
  (-12, ⟨![true,false,true,false,false,false,false,false], 0,1,2,3, 0⟩),
  (20, ⟨![true,true,false,false,true,true,false,true], 2,4,6,7, 1⟩),
  (2, ⟨![true,false,false,true,false,true,true,false], 0,4,5,7, 4⟩),
  (20, ⟨![true,true,false,false,true,false,true,true], 2,4,5,6, 1⟩),
  (4, ⟨![true,false,true,true,false,true,false,true], 1,2,4,7, 0⟩),
  (-2, ⟨![true,false,true,true,false,true,false,true], 1,5,6,7, 0⟩),
  (2, ⟨![true,false,true,true,false,true,false,true], 2,4,5,6, 3⟩),
  (-12, ⟨![true,true,true,false,false,true,true,false], 0,3,5,7, 2⟩),
  (4, ⟨![true,false,true,false,false,true,false,true], 1,5,6,7, 0⟩),
  (-12, ⟨![true,false,true,true,false,false,false,false], 0,1,2,4, 0⟩),
  (-12, ⟨![true,false,false,true,true,true,false,false], 0,1,3,6, 0⟩),
  (-14, ⟨![true,false,false,true,true,false,true,false], 0,1,3,7, 0⟩),
  (2, ⟨![true,false,false,true,true,false,true,false], 0,5,6,7, 5⟩)]

def mirror (d : Probe 8) : Probe 8 :=
  ⟨fun i => d.mask (3 - i) == d.mask 3, 3-d.x, 3-d.y, 3-d.u, 3-d.v, 2-d.start⟩

def reflected : Law 8 := tests.map fun t => (t.1,mirror t.2)

set_option maxHeartbeats 1500000 in
-- Check all 54 marked cuts by reduction.
theorem tests_valid : Valid tests := by decide +kernel
set_option maxHeartbeats 1500000 in
-- Check all 54 marked cuts by reduction.
theorem reflected_valid : Valid reflected := by decide +kernel

abbrev balance (w : Rim) := weight w tests - weight w reflected =
    4 * (pay w 5 - pay w 6)

abbrev Check (w : Rim) := Proper w → ¬ fill w → balance w ∨ escape w

set_option maxHeartbeats 8000000 in
-- Normalize three sites, then check the remaining five by reduction.
private theorem back : ∀ i j k l m : Ink, Check ![0,(0,1),0,i,j,k,l,m] := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Normalize three sites, then check the remaining five by reduction.
private theorem across : ∀ i j k l m : Ink, Check ![0,(0,1),(1,0),i,j,k,l,m] := by
  decide +kernel

variable {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin 8 → W} {p : W → Ink}

private theorem permute (ok : Vertex.Proper H p) (x y : Ink) :
    Vertex.Route H p (fix x y ∘ p) := Crown.paint ok (y+x+(0,1)) x

theorem pointwise (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (stall : ∀ q, Vertex.Route H p q → ¬ fill (q ∘ z)) : balance (p ∘ z) := by
  have named (q : W → Ink) (rq : Vertex.Route H p q) (zero : q (z 0) = 0)
      (one : q (z 1) = (0,1)) (two : q (z 2) = 0 ∨ q (z 2) = (1,0)) :
      balance (q ∘ z) := by
    let w := q ∘ z
    have test : Check w := by
      have e : ![0,(0,1),w 2,w 3,w 4,w 5,w 6,w 7] = w := by
        funext i
        fin_cases i
        · exact zero.symm
        · exact one.symm
        all_goals rfl
      rw [← e]
      change w 2 = 0 ∨ w 2 = (1,0) at two
      rcases two with t|t
      · rw [t]; exact back _ _ _ _ _
      rw [t]; exact across _ _ _ _ _
    have good := Vertex.route_proper ok rq
    apply (test (fun i => good (disk.rim i)) (stall q rq)).resolve_right
    intro h
    obtain ⟨r,s,f⟩ := escape_route h disk q good rfl
    exact stall r (rq.trans s) f
  let x := p (z 0)
  let y := p (z 1)
  let q := fix x y ∘ p
  have rq : Vertex.Route H p q := Crown.paint ok (y+x+(0,1)) x
  have zero : q (z 0) = 0 := fix_first _ _
  have one : q (z 1) = (0,1) := fix_next (ok (disk.rim 0))
  have no : q (z 2) ≠ (0,1) := by
    rw [← one]
    exact (Vertex.route_proper ok rq (disk.rim 1)).symm
  have result : balance (q ∘ z) := by
    have cases : q (z 2) = 0 ∨ q (z 2) = (1,0) ∨ q (z 2) = (1,1) :=
      (show ∀ x : Ink, x ≠ (0,1) → x = 0 ∨ x = (1, 0) ∨ x = (1,1) by decide +kernel) _ no
    rcases cases with t|t|t
    · exact named q rq zero one (.inl t)
    · exact named q rq zero one (.inr t)
    have r : Vertex.Route H q (fix 0 0 ∘ q) :=
      permute (Vertex.route_proper ok rq) 0 0
    have u := named _ (rq.trans r) (by simp only [Function.comp_apply,zero]; decide +kernel)
      (by simp only [Function.comp_apply,one]; decide +kernel)
      (.inr (by simp only [Function.comp_apply,t]; decide +kernel))
    simpa only [balance,Function.comp_assoc,fixed_weight,pay_fix] using u
  simpa only [q,balance,Function.comp_assoc,fixed_weight,pay_fix] using result

theorem equal_sum (disk : PlanarCuts H z) {S : Finset (W → Ink)} (cl : Closed H S)
    (stall : ∀ p ∈ S, ¬ fill (p ∘ z)) :
    ∑ p ∈ S, pay (p ∘ z) 5 = ∑ p ∈ S, pay (p ∘ z) 6 := by
  have stay (p) (hp : p ∈ S) (q) (r : Vertex.Route H p q) : q ∈ S := by
    induction r with
    | refl => exact hp
    | tail _ h ih => exact cl.step _ ih _ h
  have h := Finset.sum_congr (s₁ := S) rfl fun p hp =>
    pointwise disk (cl.good p hp) (fun q r => stall q (stay p hp q r))
  rw [Finset.sum_sub_distrib,sum_zero disk.divides tests_valid cl,
    sum_zero disk.divides reflected_valid cl,← Finset.mul_sum,
    Finset.sum_sub_distrib] at h
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
