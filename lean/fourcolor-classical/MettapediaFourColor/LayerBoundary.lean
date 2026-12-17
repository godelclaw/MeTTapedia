import MettapediaFourColor.LayerDistance

/-! # The limit of a source-set reformulation

If sources are unrestricted, even distance zero or one suffices whenever
a four-colouring exists. Selecting them from geometry without assuming
a colouring is the substantive obligation.
-/
namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (r : Data G) (s : SphericalSixStarSupply.Sphere G r)

include s in
theorem binary (p q : V → F2) (alt : Alternates G p q) :
    Admissible G (fun u => (p u).val) := by
  let R := r.toRotationSystem
  have two (u : V) : (p u).val < 2 := (p u).val_lt
  have one : bit (fun u => (p u).val) = p := by
    funext u
    exact ZMod.natCast_zmod_val (p u)
  refine (test r s).mpr ⟨?_,q,one.symm ▸ alt⟩
  constructor
  · intro u v _
    have := two u
    omega
  intro u nz
  have nontriv : Nontrivial V := ⟨⟨_,_,r.outer.adj.ne⟩⟩
  obtain ⟨w,uw⟩ := s.connected.preconnected.exists_adj_of_nontrivial u
  let d : R.D := ⟨(u,w),uw⟩
  have e (x : R.D) : G.Adj x.fst (R.phi x).fst := by
    have j : (R.phi x).fst = x.snd := R.vert_rho _
    rw [j]
    exact x.adj
  have close := e (R.phi (R.phi d))
  rw [EulerianDartGeometry.triangular R (EulerianSphere.ofSimple r s)] at close
  have opp : ∃ v, G.Adj u v ∧ p u ≠ p v := by
    by_contra! same
    have a := same _ (e d)
    have b := same _ close.symm
    exact ((sphere G p r s).mp ⟨q,alt⟩).1 d ⟨a,a.symm.trans b⟩
  obtain ⟨v,a,b⟩ := opp
  refine ⟨v,a,?_⟩
  have diff : (p u).val ≠ (p v).val := fun eq => b (ZMod.val_injective 2 eq)
  have := two u
  have := two v
  omega

include s in
theorem unrestricted :
    Nonempty (G.Coloring Mettapedia.GraphTheory.FourColor.Color) ↔
      ∃ h, Admissible G h ∧ ∀ u, h u ≤ 1 := by
  constructor
  · rintro ⟨C⟩
    refine ⟨_,binary r s (fun u => (C u).1) (fun u => (C u).2) ?_,?_⟩
    · exact fun _ _ e eq => C.valid e.1 (Prod.ext e.2 eq)
    · intro u
      exact Nat.le_of_lt_succ ((C u).1.val_lt)
  · rintro ⟨h,a,_⟩
    obtain ⟨_,q,good⟩ := (test r s).mp a
    exact ⟨colouring G (bit h) q good (fun _ => 0)⟩

end
end FourColor.Layer
