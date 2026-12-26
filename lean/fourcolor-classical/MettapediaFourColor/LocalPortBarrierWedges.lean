import MettapediaFourColor.LocalPortBarrierShape

/-!
# The case without a hexagon

A face longer than six forces a thirteenth pentagon. If all faces
are pentagons, the two outside faces at the ends of the central
edge give two disjoint edges among the tips.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {v : Fin 8 ↪ V} {u : Fin 6 ↪ V} {a b c d e f h : V}

include sphere g in
theorem thirteen (long : ∃ f, 6 < ShortFaces.size D.toRotationSystem f) (S : Finset V) :
    13 ≤ (same K S).card := by
  let R := D.toRotationSystem
  let X := Finset.univ.filter fun f => ShortFaces.size R f = 5
  let F := fun d : K.Dart => dartOrbitFace R d
  have sub : X ⊆ (same K S).image F := by
    intro f m
    obtain ⟨d,k,e⟩ := pentagon D S f (Finset.mem_filter.mp m).2
    exact Finset.mem_image.mpr ⟨d,k,e⟩
  apply le_trans _ ((Finset.card_le_card sub).trans Finset.card_image_le)
  have low : ∀ f, 5 ≤ ShortFaces.size R f := Contact.girth D sphere g
  obtain ⟨f,t⟩ := long
  change 6 < ShortFaces.size R f at t
  have bound : (∑ _ : OrbitFace R, (6 : ℕ)) <
      ∑ i, (ShortFaces.size R i + if ShortFaces.size R i = 5 then 1 else 0) := by
    apply Finset.sum_lt_sum
    · intro i _
      have := low i
      split <;> omega
    exact ⟨f,Finset.mem_univ _,by omega⟩
  have sizes : ∑ i, ShortFaces.size R i = Fintype.card R.D :=
    sum_card_orbitFaceDarts_eq_card_darts R
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.card_univ,
    Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one,sizes] at bound
  have a := R.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have b := R.card_darts_eq_twice_card_edges
  have c := sphere.spherical.euler
  unfold X
  unfold R at bound a b ⊢
  omega

include sphere g in
theorem third_face (all : ∀ f, ShortFaces.size D.toRotationSystem f = 5)
    (top : Local.Rim K (around D) x a b c y)
    (bottom : Local.Rim K (around D) y d e f x)
    (distinct : a ≠ f)
    (aa : K.Adj a z) (ff : K.Adj f h)
    (xz : x ≠ z) (bz : b ≠ z) (eh : e ≠ h) (xh : x ≠ h) :
    K.Adj z h := by
  have r := around_rho D sphere g
  let m : K.Dart := ⟨(a,x),top.ij.symm⟩
  obtain ⟨s,t,l,q⟩ := face_five D m (all _)
  change Local.Rim K (around D) x s t l a at q
  have sf := (r.cycle bottom.lm.symm top.mi.symm top.ij
    (bottom.step.step.step.ik r) distinct.symm (top.step.step.step.step.ik r)
    bottom.rm).2
  have xs : s = f := q.ri.symm.trans sf
  subst s
  have ht := (r.cycle bottom.kl.symm bottom.lm ff (bottom.step.step.ik r)
    eh xh bottom.rl).1
  have th := q.rj.symm.trans ht
  subst t
  have get := (r.cycle top.ij.symm top.jk aa (top.ik r) xz bz top.rj).1
  have eq := (r.corner g q.lm.symm q.rm).2
  rw [top.rj,get] at eq
  exact eq.symm ▸ q.kl.symm

include sphere g in
theorem octagon_edges (all : ∀ f, ShortFaces.size D.toRotationSystem f = 5)
    (b : Joined K (around D) v) (r : Spokes K (rimSet v) (index8.trans v) u) :
    K.Adj (u 0) (u 3) ∧ K.Adj (u 5) (u 2) := by
  have ne (i j) : v i ≠ u j := fun e => r.away j (e ▸ on_rim v i)
  exact ⟨third_face g sphere all b.top b.bottom (v.injective.ne (by decide)) (r.edge 0)
    (r.edge 3) (ne _ _) (ne _ _) (ne _ _) (ne _ _),
    third_face g sphere all b.bottom b.top (v.injective.ne (by decide)) (r.edge 5)
      (r.edge 2) (ne _ _) (ne _ _) (ne _ _) (ne _ _)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
