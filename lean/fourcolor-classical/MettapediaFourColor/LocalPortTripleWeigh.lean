import MettapediaFourColor.LocalPortTripleExit

/-!
# Three alternative assignments per middle opening

Each signed test cancels on a closed set of actual colourings.
For a fixed seven-site word, count the proper path assignments
with a new hub colour, and the assignments conflicting only at
the middle spoke. Unless a direct filling or a cut succeeds,
four times the excess over three copies of the latter count
dominates the sum of the tests and their reflections.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def tests : Law 7 := [
  (7, ⟨![true,false,true,false,true,true,false], 0,3,4,6, 3⟩),
  (-12, ⟨![true,true,true,true,false,true,false], 0,4,5,6, 3⟩),
  (4, ⟨![true,false,true,false,true,false,true], 2,3,4,5, 2⟩),
  (12, ⟨![true,false,true,false,false,false,false], 0,1,2,3, 0⟩),
  (2, ⟨![true,false,true,false,true,false,false], 0,1,2,3, 0⟩),
  (-6, ⟨![true,false,true,true,true,false,true], 1,2,5,6, 0⟩),
  (-4, ⟨![true,false,true,true,false,true,false], 0,1,2,6, 0⟩),
  (-3, ⟨![true,false,true,true,false,true,false], 1,2,4,5, 1⟩),
  (-6, ⟨![true,false,true,true,false,true,true], 1,2,4,5, 0⟩),
  (-12, ⟨![true,true,true,false,false,true,false], 0,3,5,6, 2⟩),
  (4, ⟨![true,false,false,true,false,true,false], 0,1,3,4, 0⟩),
  (4, ⟨![true,false,false,true,false,true,false], 1,3,4,5, 2⟩),
  (-2, ⟨![true,false,false,true,false,true,false], 3,4,5,6, 3⟩),
  (3, ⟨![true,true,false,true,false,true,false], 0,2,3,4, 1⟩),
  (1, ⟨![true,true,false,true,false,true,false], 0,2,3,6, 1⟩),
  (6, ⟨![true,true,false,true,false,true,false], 0,4,5,6, 4⟩),
  (-6, ⟨![true,true,false,true,false,false,false], 0,2,3,4, 1⟩),
  (-12, ⟨![true,true,false,true,false,true,true], 2,3,4,5, 1⟩),
  (4, ⟨![true,true,false,false,true,false,true], 2,4,5,6, 1⟩)]

def mirror (d : Probe 7) : Probe 7 :=
  ⟨fun i => d.mask (-i), -d.x, -d.y, -d.u, -d.v, -d.start - 1⟩

def reflected : Law 7 := tests.map fun t => (t.1,mirror t.2)

theorem tests_valid : Valid tests := by decide +kernel
theorem reflected_valid : Valid reflected := by decide +kernel

abbrev excess (w : Rim) := weight w tests + weight w reflected ≤
    4 * (offers w - 3 * demand w)

abbrev Check (w : Rim) := Proper w → ¬ fill w → excess w ∨ escape w

set_option maxHeartbeats 1300000 in
-- The kernel checks all choices for four free boundary sites.
private theorem back : ∀ i j k l : Ink, Check ![0,(0,1),0,i,j,k,l] := by
  decide +kernel

set_option maxHeartbeats 1300000 in
-- The kernel checks all choices for four free boundary sites.
private theorem across : ∀ i j k l : Ink, Check ![0,(0,1),(1,0),i,j,k,l] := by
  decide +kernel

variable {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin 7 → W} {p : W → Ink}

private theorem permute (ok : Vertex.Proper H p) (x y : Ink) :
    Vertex.Route H p (fix x y ∘ p) := Crown.paint ok (y+x+(0,1)) x

theorem pointwise (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (stall : ∀ q, Vertex.Route H p q → ¬ fill (q ∘ z)) : excess (p ∘ z) := by
  have named (q : W → Ink) (rq : Vertex.Route H p q) (zero : q (z 0) = 0)
      (one : q (z 1) = (0,1)) (two : q (z 2) = 0 ∨ q (z 2) = (1,0)) :
      excess (q ∘ z) := by
    let w := q ∘ z
    have test : Check w := by
      have e : ![0,(0,1),w 2,w 3,w 4,w 5,w 6] = w := by
        funext i
        fin_cases i
        · exact zero.symm
        · exact one.symm
        all_goals rfl
      rw [← e]
      change w 2 = 0 ∨ w 2 = (1,0) at two
      rcases two with t|t
      · rw [t]; exact back _ _ _ _
      rw [t]; exact across _ _ _ _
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
  have result : excess (q ∘ z) := by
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
    simpa only [excess,Function.comp_assoc,fixed_weight,offers_fix,demand_fix] using u
  simpa only [q,excess,Function.comp_assoc,fixed_weight,offers_fix,demand_fix] using result

theorem triple (disk : PlanarCuts H z) {S : Finset (W → Ink)} (cl : Closed H S)
    (stall : ∀ p ∈ S, ¬ fill (p ∘ z)) :
    3 * ∑ p ∈ S, demand (p ∘ z) ≤ ∑ p ∈ S, offers (p ∘ z) := by
  have stay (p) (hp : p ∈ S) (q) (r : Vertex.Route H p q) : q ∈ S := by
    induction r with
    | refl => exact hp
    | tail _ h ih => exact cl.step _ ih _ h
  have h := Finset.sum_le_sum (s := S) fun p hp =>
    pointwise disk (cl.good p hp) (fun q r => stall q (stay p hp q r))
  rw [Finset.sum_add_distrib,sum_zero disk.divides tests_valid cl,
    sum_zero disk.divides reflected_valid cl,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Finset.mul_sum] at h
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
