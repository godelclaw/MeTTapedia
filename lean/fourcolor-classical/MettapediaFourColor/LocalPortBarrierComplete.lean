import MettapediaFourColor.LocalPortBarrierPlan

/-!
# One perfect matching on the full cubic graph

All edges are actual edges of K. No choice in the exterior is made
twice. The unused rim edges are retained in the complement.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {K M : SimpleGraph V} {n : ℕ}
  {v : Fin n ↪ V} {p : Fin 6 ↪ Fin n} {u : Fin 6 ↪ V} {E : Fin n → Finset (Fin n)}
  {s : Fin n → Fin n} {T : Finset (Fin 6)} {x y : V}


variable (f : Figure K v p u E) (q : Plan p E T s)
  (a : OutsidePair K M (vacancy v u T))

include f q in
theorem Plan.unique {z : V} (l : patchEdge v p u T s x y)
    (r : patchEdge v p u T s x z) : y = z := by
  rcases l with ⟨i,n,rfl,rfl⟩|⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
  · rcases r with ⟨j,_,e,rfl⟩|⟨j,b,e,rfl⟩|⟨j,_,e,_⟩
    · exact congrArg (fun m => v (s m)) (v.injective e).symm
    · exact (n ((q.fixed i).mpr ⟨j,b,v.injective e⟩)).elim
    exact (f.off _ _ e).elim
  · rcases r with ⟨j,d,e,_⟩|⟨j,_,e,rfl⟩|⟨j,_,e,_⟩
    · exact (d ((q.fixed j).mpr ⟨k,t,v.injective e.symm⟩)).elim
    · exact congrArg u (p.injective (v.injective e)).symm
    exact (f.off _ _ e).elim
  rcases r with ⟨_,_,e,_⟩|⟨_,_,e,_⟩|⟨j,_,e,rfl⟩
  · exact (f.off _ _ e.symm).elim
  · exact (f.off _ _ e.symm).elim
  exact congrArg (fun m => v (p m)) (u.injective e).symm

include f q a in
theorem Plan.full : Local.Full K (filled M v p u T s) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    exact ((q.read f _ _).mp e).elim (fun h => a.sub h) (fun h => q.edge f h)
  · intro i j k l r
    rw [q.read f] at l r
    rcases l with l|l <;> rcases r with r|r
    · exact a.unique l r
    · exact (a.out l (f.patch_out r)).elim
    · exact (a.out r (f.patch_out l)).elim
    exact q.unique f l r
  intro i
  simp only [q.read f]
  by_cases vac : i ∈ vacancy v u T
  · obtain ⟨e,off⟩ := Finset.mem_sdiff.mp vac
    rcases Finset.mem_union.mp e with h|h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      have out : k ∉ T := fun m => off (Finset.mem_image_of_mem u m)
      exact ⟨_,.inr (.inr (.inr ⟨k,out,rfl,rfl⟩))⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    by_cases fix : s k = k
    · obtain ⟨j,d,rfl⟩ := (q.fixed k).mp fix
      exact ⟨_,.inr (.inr (.inl ⟨j,d,rfl,rfl⟩))⟩
    exact ⟨_,.inr (.inl ⟨k,fix,rfl,rfl⟩)⟩
  obtain ⟨j,e⟩ := a.meet _ vac
  exact ⟨j,.inl e⟩

include f q a in
theorem Plan.keep {i j : Fin n} (e : j ∈ E i) (free : s i ≠ j) :
    (K \ filled M v p u T s).Adj (v i) (v j) := by
  refine ⟨(f.internal _ _).mpr e,?_⟩
  rw [q.read f]
  rintro (m|⟨k,_,a,b⟩|⟨_,_,_,b⟩|⟨_,_,a,_⟩)
  · exact a.out m (f.rim i)
  · exact free ((congrArg s (v.injective a).symm).trans (v.injective b))
  · exact f.off _ _ b
  exact f.off _ _ a

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
