import MettapediaFourColor.LocalPortPhaseExact

/-!
# Supply test on the complement of a proposed matching

Place one copy of the same nonzero demand at every vertex.
The matching extends to two disjoint matchings precisely when
each remaining component has even order. This test needs neither
a target colouring nor a choice of alternating phase.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K M N : SimpleGraph V} {a b : Ink} {f h t : Sym2 V → Ink}
  {x y : V}

variable [Fintype V] [DecidableRel K.Adj]

theorem balance_order {F : SimpleGraph V} (nb : b ≠ 0) :
    Balanced F (fun _ => b) ↔
      ∀ i, Even (Finset.univ.filter (F.Reachable i)).card := by
  have two (n : ℕ) : n • b = 0 ↔ Even n := by
    rcases Nat.even_or_odd n with e|e
    · obtain ⟨k,rfl⟩ := e
      simp
    obtain ⟨k,rfl⟩ := e
    simp [two_mul,nb]
  unfold Balanced
  apply forall_congr'
  intro i
  rw [← Finset.sum_filter,Finset.sum_const,two]

theorem even_complement (g : Geometry K) (m : Local.Full K M)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) :
    Ready K M ↔ Balanced (K \ M) (fun _ => b) := by
  classical
  let h := inkOff M a
  have line : tracks K h b = K \ M := by
    ext i j
    by_cases e : K.Adj i j
    · rw [on_track e,sdiff_adj]
      by_cases q : M.Adj i j <;> simp [h,inkOff,e,q,na,d]
    exact ⟨fun y => (e y.1).elim,fun y => (e y.1).elim⟩
  have request : Boundary K (holes b h) (fun _ => b) := by
    intro i j k l ij ik il jk jl kl
    obtain ⟨u,r⟩ := m.hit i
    have read (v) : holes b h s(i,v) = if v = u then b else 0 := by
      have q : M.Adj i v ↔ v = u := ⟨fun z => m.unique z r,fun z => z.symm ▸ r⟩
      by_cases p : v = u <;> simp [holes,h,inkOff,q,p,na,r]
    rw [read,read,read]
    rcases list_three g ij ik il jk jl kl _ (m.sub r) with rfl|rfl|rfl <;>
      simp [jk,jl,kl,jk.symm,jl.symm,kl.symm]
  constructor
  · rintro ⟨_,N,n,off⟩
    apply (completion g (show K \ M ≤ K from fun _ _ e => e.1) request).mp
    refine ⟨_,n.off g b,?_⟩
    intro i j e no
    have t : M.Adj i j := Classical.byContradiction fun ne => no ⟨e,ne⟩
    simp [holes,h,inkOff,t,off i j t]
  intro parity
  have total : amount K (holes b h) = fun _ => b := by
    funext i
    obtain ⟨j,k,l,ij,ik,il,jk,jl,kl⟩ := three_at g i
    rw [amount_at g ij ik il jk jl kl]
    exact request i j k l ij ik il jk jl kl
  obtain ⟨k,r⟩ := (route_holes (f := h) (a := b) g).mpr (by rwa [line,total])
  have done : Sound K (h + (holes b h + k)) :=
    ⟨by simpa only [zero_add] using (show Boundary K h 0 from m.off g a).add r.2.2,
     fun _ _ e => filled nb r e⟩
  refine ⟨m,_,done.full g na,?_⟩
  intro i j e q
  have zero := r.1 (show ¬(tracks K h b).Adj i j by rw [line]; exact fun p => p.2 e)
  have read := q.2.resolve_left (done.2 q.1)
  exact d (by simpa [holes,h,inkOff,e,zero] using read.symm)

theorem fit_components (g : Geometry K) (s : Boundary K f 0)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) {U : Set (Sym2 V)} :
    Fits K f a b U ↔ ∃ M, Local.Full K M ∧
      Balanced (K \ M) (fun _ => b) ∧ overlap f a M ⊆ U := by
  rw [fits_iff g s na nb d]
  constructor
  · rintro ⟨M,q,r⟩
    exact ⟨M,q.1,(even_complement g q.1 na nb d).mp q,r⟩
  rintro ⟨M,m,p,r⟩
  exact ⟨M,(even_complement g m na nb d).mpr p,r⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
