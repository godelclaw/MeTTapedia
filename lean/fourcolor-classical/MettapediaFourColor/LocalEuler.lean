import MettapediaFourColor.LocalPentagon
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCyclicOrder

/-!
# The spherical source of a single exposed pair

Euler supplies a short orbit of the facial permutation. Girth and
nonbacktracking turn it into the five ordered corners of the exchange.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceCyclicOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem short_orbit : ∃ d : G.Dart, ∃ n : ℕ, 0 < n ∧ n ≤ 5 ∧
    (D.toRotationSystem.phi ^ n) d = d := by
  classical
  let R := D.toRotationSystem
  have found : ∃ d, (R.faceOrbit d).card ≤ 5 := by
    by_contra! h
    have low (face : OrbitFace R) : 6 ≤ (orbitFaceDarts R face).card := by
      obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R face
      rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact h d
    have s : 6 * Fintype.card (OrbitFace R) ≤
        ∑ face : OrbitFace R, (orbitFaceDarts R face).card := by
      simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] using
        (Finset.sum_le_sum (s := Finset.univ) (fun face _ => low face))
    rw [sum_card_orbitFaceDarts_eq_card_darts] at s
    have t := R.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
    have e := R.card_darts_eq_twice_card_edges
    have a := sphere.spherical.euler
    change (Fintype.card V : Int) - Fintype.card G.edgeSet +
      Fintype.card (OrbitFace R) = 2 at a
    omega
  obtain ⟨d,b⟩ := found
  exact ⟨d,_,Finset.card_pos.mpr ⟨d,R.mem_faceOrbit_self d⟩,b,
    (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)⟩

theorem next_corner (d : G.Dart) :
    G.Adj d.fst (D.toRotationSystem.phi d).fst ∧
    around D (D.toRotationSystem.phi d).fst d.fst =
      (D.toRotationSystem.phi (D.toRotationSystem.phi d)).fst := by
  have h (e : G.Dart) : (D.toRotationSystem.phi e).fst = e.snd :=
    D.vertexRotation_fst e.symm
  rw [h (D.toRotationSystem.phi d),h d]
  exact ⟨d.adj,around_eq D d.adj.symm⟩

include sphere in
theorem has_rim (g : Geometry G) : ∃ i j k l m, Rim G (around D) i j k l m := by
  obtain ⟨d,n,pos,le,h⟩ := short_orbit D sphere
  let F := D.toRotationSystem.phi
  let i := d.fst
  let j := (F d).fst
  let k := (F (F d)).fst
  let l := (F (F (F d))).fst
  let m := (F (F (F (F d)))).fst
  let o := (F (F (F (F (F d))))).fst
  obtain ⟨a,b⟩ : G.Adj i j ∧ around D j i = k := next_corner D d
  obtain ⟨c,e⟩ : G.Adj j k ∧ around D k j = l := next_corner D (F d)
  obtain ⟨s,t⟩ : G.Adj k l ∧ around D l k = m := next_corner D (F (F d))
  obtain ⟨u,v⟩ : G.Adj l m ∧ around D m l = o := next_corner D (F (F (F d)))
  have r := around_rho D sphere g
  have ik : i ≠ k := (r.away a.symm).symm.trans_eq b
  have jl : j ≠ l := (r.away c.symm).symm.trans_eq e
  have z := congrArg (fun x : G.Dart => x.fst) h
  interval_cases n
  · exact (a.ne (show j = i from z).symm).elim
  · exact (ik (show k = i from z).symm).elim
  · exact (g.triangle a c ((show l = i from z) ▸ s)).elim
  · exact (jl (g.square a c s ((show m = i from z) ▸ u) ik)).elim
  have oi : o = i := z
  have w := next_corner D (F (F (F (F d))))
  change G.Adj m o ∧ around D o m = (F (F (F (F (F (F d)))))).fst at w
  have y : F (F (F (F (F d)))) = d := h
  rw [y,oi] at w
  exact ⟨i,j,k,l,m,a,c,s,u,w.1,w.2,b,e,t,v.trans oi⟩

end
end FourColor.Augment.Local
