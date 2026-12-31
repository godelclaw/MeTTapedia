import MettapediaFourColor.HexEarModel

/-!
# Reading all eighteen contacts from either geometric cut
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W}

variable {C D : Set W} {K : N → Set W}

/-- The branches may grow behind the retained cycle. Both tips at
position three can occupy a single branch in the smaller graph. -/
structure Packing (H : SimpleGraph W) (C : Set W) (z z' : Fin 6 → W)
    (L R : Set W) (K : N → Set W) : Prop where
  blocks : Branches H K
  inc : ∀ i, branches z z' L R i ⊆ K i
  back : ∀ i, i ≠ 0 → z' i ∈ K (rim i)
  front : ∀ ⦃i v⦄, v ∈ Cᶜ → v ∈ K i → ∃ j, rim j = i ∧ z j = v
  strict : ∃ v, v ∉ Cᶜ ∧ ∀ i, K i ≠ {v}

theorem Packing.sits (f : Packing H C z z' L R K) (i) : z i ∈ K (rim i) := by
  apply f.inc
  rw [at_rim]
  rfl

variable (e : Frame H A B C D z z') (p : Poles H B z' L R)
  (f : Packing H C z z' L R K)

include e p f

theorem Frame.contacts : ∀ ⦃i j⦄, cap.Adj i j → Meets H (K i) (K j) := by
  have link (i) : Meets H (K (rim i)) (K (rim (i+1))) :=
    ⟨_,f.sits i,_,f.sits _,e.first.rim i⟩
  have t : z' 0 ∈ K 6 := f.inc _ rfl
  have l : L ⊆ K 7 := f.inc 7
  have g : R ⊆ K 8 := f.inc 8
  have arc (i : Fin 6) (n : i ≠ 0) (k : i.val ≤ 3) : Meets H (K 7) (K (rim i)) := by
    obtain ⟨v,h,a⟩ := p.arc i k
    exact ⟨_,l h,_,f.back i n,a.symm⟩
  have way (i : Fin 6) (n : i ≠ 0) (k : 3 ≤ i.val) : Meets H (K 8) (K (rim i)) := by
    obtain ⟨v,h,a⟩ := p.way i (.inr k)
    exact ⟨_,g h,_,f.back i n,a.symm⟩
  obtain ⟨u,i,a⟩ := p.arc 0 (by decide)
  obtain ⟨v,j,b⟩ := p.way 0 (.inl rfl)
  obtain ⟨r,k,s,m,c⟩ := p.link
  have all : ∀ x ∈ edgeList, Meets H (K x.1) (K x.2) := by
    simp only [edgeList,List.forall_mem_cons]
    refine ⟨link 0,link 1,link 2,link 3,link 4,link 5,⟨_,t,_,f.sits 0,e.join.symm⟩,
      ⟨_,t,_,f.back 1 (by decide),e.second.rim 0⟩,
      ⟨_,t,_,f.back 5 (by decide),(e.second.rim 5).symm⟩,
      arc 1 (by decide) (by decide),arc 2 (by decide) (by decide),
      arc 3 (by decide) (by decide),way 3 (by decide) (by decide),
      way 4 (by decide) (by decide),way 5 (by decide) (by decide),
      ⟨_,t,_,l i,a⟩,⟨_,t,_,g j,b⟩,⟨_,l k,_,g m,c⟩,?_⟩
    simp
  rintro i j (u|v)
  · exact all (i,j) u
  exact (all (j,i) v).flip

theorem Frame.cap_model : CapModel H Cᶜ K z := by
  refine ⟨⟨f.blocks,e.contacts p f,f.strict,?_⟩,f.sits,
    fun i => (e.first.outside i).1,f.front⟩
  intro i j v w a b g h m
  obtain ⟨i,rfl,rfl⟩ := f.front a g
  obtain ⟨j,rfl,rfl⟩ := f.front b h
  rcases e.first.chord i j m with rfl|rfl
  · exact rim_edge i
  · exact (rim_edge j).symm

omit e f p in
theorem Seam.cap_model [Finite W] (s : Seam H A B z z') (p : Poles H B z' L R) (n : 3 ≤ B.ncard) :
    CapModel H (kept B z') (branches z z' L R) z := by
  refine s.frame.cap_model p ⟨s.frame.blocks p,fun _ => Set.Subset.rfl,?_,
    fun _ _ g h => p.rim_only h g,s.frame.strict p n⟩
  intro i d
  rw [at_rim,s.path i d]
  rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
