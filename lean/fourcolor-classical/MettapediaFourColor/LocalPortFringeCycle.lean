import MettapediaFourColor.LocalPortFringeEnds

/-!
# A short separating set must be a chordless pentagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)

private def pentagon {H : SimpleGraph W} (x y b t a : W)
    (diff : x ≠ y ∧ x ≠ b ∧ x ≠ t ∧ x ≠ a ∧ y ≠ b ∧ y ≠ t ∧ y ≠ a ∧
      b ≠ t ∧ b ≠ a ∧ t ≠ a)
    (edges : H.Adj x y ∧ H.Adj y b ∧ H.Adj b t ∧ H.Adj t a ∧ H.Adj a x)
    (bare : ¬H.Adj x b ∧ ¬H.Adj x t ∧ ¬H.Adj y t ∧ ¬H.Adj y a ∧ ¬H.Adj b a) :
    cycleGraph 5 ↪g H := by
  obtain ⟨xy,xb,xt,xa,yb,yt,ya,bt,ba,ta⟩ := diff
  obtain ⟨p,q,r,s,u⟩ := edges
  obtain ⟨m,n,l,w,h⟩ := bare
  let z : Fin 5 → W := ![x,y,b,t,a]
  refine { toFun := z, inj' := ?_, map_rel_iff' := ?_ }
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [z]
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all +decide [z,adj_comm]


/-- Any two nonadjacent neighbours force the other vertices of a
five-site set to form a clique if both have at least three neighbours. -/
private theorem two (small : s.card ≤ 5) (m : s.Nonempty)
    (apart : ∀ i ∈ s, ∃ a ∈ s, ∃ b ∈ s, G.Adj i a ∧ G.Adj i b ∧ a ≠ b ∧ ¬G.Adj a b)
    (d : WheelGeometricDomain.Data R) :
    ∃ i ∈ s, (spokesIn G s i).card ≤ 2 := by
  classical
  by_contra! high
  obtain ⟨x,mx⟩ := m
  obtain ⟨a,ma,b,mb,_,_,ab,free⟩ := apart x mx
  let l := s \ {a,b}
  have sub : ({a,b} : Finset W) ⊆ s := by simp [Finset.insert_subset_iff,ma,mb]
  have low : l.card ≤ 3 := by
    have := Finset.card_sdiff_add_card_eq_card sub
    simp [ab] at this
    unfold l
    omega
  have one : spokesIn G s a = l := by
    refine Finset.eq_of_subset_of_card_le ?_ (low.trans (high a ma))
    intro i hi
    obtain ⟨mi,e⟩ := mem_spokesIn.mp hi
    exact Finset.mem_sdiff.mpr ⟨mi,by simp [e.ne.symm, show i ≠ b from fun h => free (h ▸ e)]⟩
  have two : spokesIn G s b = l := by
    refine Finset.eq_of_subset_of_card_le ?_ (low.trans (high b mb))
    intro i hi
    obtain ⟨mi,e⟩ := mem_spokesIn.mp hi
    exact Finset.mem_sdiff.mpr ⟨mi,by simp [e.ne.symm, show i ≠ a from fun h => free (h ▸ e.symm)]⟩
  obtain ⟨u,mu,v,mv,au,av,uv,no⟩ := apart a ma
  have eq := one.trans two.symm
  have bu := (mem_spokesIn.mp (eq ▸ (mem_spokesIn.mpr ⟨mu,au⟩) : u ∈ spokesIn G s b)).2
  have bv := (mem_spokesIn.mp (eq ▸ (mem_spokesIn.mpr ⟨mv,av⟩) : v ∈ spokesIn G s b)).2
  exact no ((d.four_cycle_chord _ _ _ _ au bu.symm bv av.symm ab uv).resolve_left free)

include geo

theorem short_ring (small : s.card ≤ 5) (m : s.Nonempty)
    (apart : ∀ i ∈ s, ∃ a ∈ s, ∃ b ∈ s, G.Adj i a ∧ G.Adj i b ∧ a ≠ b ∧ ¬G.Adj a b) :
    ∃ x ∈ s, (spokesIn G s x).card ≤ 2 ∧
      ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v i ↔ i ∈ s := by
  classical
  obtain ⟨x,mx,low⟩ := two small m apart geo
  obtain ⟨a,ma,b,mb,xa,xb,ab,free⟩ := apart x mx
  have contents : spokesIn G s x = {a,b} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (low.trans (by simp [ab]))
    simp [Finset.insert_subset_iff,ma,mb,xa,xb]
  have third {z : W} (mz : z ∈ s) : ∃ q ∈ s, G.Adj z q ∧ q ≠ x := by
    obtain ⟨p,hp,q,hq,zp,zq,pq,_⟩ := apart z mz
    by_cases h : p = x
    · exact ⟨q,hq,zq,h ▸ pq.symm⟩
    exact ⟨p,hp,zp,h⟩
  obtain ⟨y,my,ay,yx⟩ := third ma
  obtain ⟨z,mz,bz,zx⟩ := third mb
  have yb : y ≠ b := fun h => free (h ▸ ay)
  have za : z ≠ a := fun h => free (h ▸ bz.symm)
  have xy : ¬ G.Adj x y := by
    intro e
    have l := mem_spokesIn.mpr ⟨my,e⟩
    simp [contents,yb,ay.ne.symm] at l
  have xz : ¬ G.Adj x z := by
    intro e
    have l := mem_spokesIn.mpr ⟨mz,e⟩
    simp [contents,za,bz.ne.symm] at l
  have by' : ¬G.Adj b y := fun e => xy
    ((geo.four_cycle_chord _ _ _ _ xa ay e.symm xb.symm yx.symm ab).resolve_right free)
  have az : ¬G.Adj a z := fun e => xz
    ((geo.four_cycle_chord _ _ _ _ xa e bz.symm xb.symm zx.symm ab).resolve_right free)
  have yz : y ≠ z := fun h => az (h ▸ ay)
  have all : ({x,a,y,z,b} : Finset W) = s := by
    refine Finset.eq_of_subset_of_card_le (by
      simp [Finset.insert_subset_iff,mx,ma,my,mz,mb]) (small.trans ?_)
    simp [xa.ne,yx.symm,zx.symm,xb.ne,ay.ne,za.symm,ab,yz,yb,bz.ne.symm]
  have link : G.Adj y z := by
    obtain ⟨u,mu,v,mv,yu,yv,uv,_⟩ := apart y my
    have opt (q) (mq : q ∈ s) (eq : G.Adj y q) : q = a ∨ q = z := by
      rw [← all] at mq
      simp only [Finset.mem_insert,Finset.mem_singleton] at mq
      rcases mq with rfl|rfl|rfl|rfl|rfl
      · exact (xy eq.symm).elim
      · exact .inl rfl
      · exact (eq.ne rfl).elim
      · exact .inr rfl
      exact (by' eq.symm).elim
    rcases opt u mu yu with u|u
    · exact (opt v mv yv).elim (fun h => (uv (u.trans h.symm)).elim) (fun h => h ▸ yv)
    exact u ▸ yu
  let f := pentagon x a y z b
    ⟨xa.ne,yx.symm,zx.symm,xb.ne,ay.ne,za.symm,ab,yz,yb,bz.ne.symm⟩
    ⟨xa,ay,link,bz.symm,xb.symm⟩ ⟨xy,xz,az,free,fun e => by' e.symm⟩
  obtain ⟨v,five,sat⟩ := geo.five_filling f
  have cover : s ⊆ G.neighborFinset v := by
    rw [← all]
    exact Finset.insert_subset ((G.mem_neighborFinset _ _).mpr (sat 0))
      (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr (sat 1))
      (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr (sat 2))
      (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr (sat 3))
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr (sat 4))))))
  have eq := Finset.eq_of_subset_of_card_le cover (by
    rw [card_neighborFinset_eq_degree,five,← all]
    simp [xa.ne,yx.symm,zx.symm,xb.ne,ay.ne,za.symm,ab,yz,yb,bz.ne.symm])
  exact ⟨x,mx,low,v,five,fun i => by rw [eq,mem_neighborFinset]⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
