import Mettapedia.Combinatorics.WitnessRigidity.SumFactorLaw

/-!
# Composition of protected differences

The product of two positive populations is observed through addition.
Negatives from just one side at a time suffice for the law to compose.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SumFactor
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B C : Set G} {a b : G}

theorem covered.inj (h : covered A B) (s : Disjoint (A + C) (B + C)) :
    Set.InjOn (fun p : G × G => p.1 + p.2) (A ×ˢ C) := by
  rintro ⟨a,c⟩ ⟨ha,hc⟩ ⟨b,d⟩ ⟨hb,hd⟩ e
  change a + c = b + d at e
  have t : a = b := by
    by_contra n
    exact (h a ha b hb n).prevents s hc hd e
  subst b
  rw [add_left_cancel e]

theorem covered.count (h : covered A B) (s : Disjoint (A + C) (B + C)) :
    (A + C).ncard = A.ncard * C.ncard := by
  let f (p : G × G) := p.1 + p.2
  have he : f '' (A ×ˢ C) = A + C := by
    ext x
    rw [Set.mem_add]
    exact ⟨fun ⟨⟨a,b⟩,⟨ha,hb⟩,e⟩ => ⟨a,ha,b,hb,e⟩,
      fun ⟨a,ha,b,hb,e⟩ => ⟨(a,b),⟨ha,hb⟩,e⟩⟩
  rw [← he,Set.InjOn.ncard_image (h.inj s),Set.ncard_prod]

theorem covered.map {H : Type*} [AddCommGroup H] (h : covered A B) (f : G →+ H) :
    covered (f '' A) (f '' B) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ n
  obtain ⟨x,hx,y,hy,e⟩ := h a ha b hb (fun t => n (congrArg f t))
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  simp only [← map_sub]
  exact e.imp (congrArg f) (congrArg f)

theorem covered.add {D E : Set G} (h : covered A B) (k : covered C D)
    (l : B + C ⊆ E) (r : A + D ⊆ E) : covered (A + C) E := by
  intro u hu v hv n
  obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hu
  obtain ⟨b,hb,d,hd,rfl⟩ := Set.mem_add.mp hv
  by_cases m : a = b
  · obtain ⟨x,hx,y,hy,e⟩ := k c hc d hd (fun t => n (congrArg₂ (· + ·) m t))
    subst b
    refine ⟨_,Set.mem_add.mpr ⟨a,ha,x,hx,rfl⟩,_,r (Set.mem_add.mpr ⟨a,ha,y,hy,rfl⟩),?_⟩
    simpa using e
  obtain ⟨x,hx,y,hy,e|e⟩ := h a ha b hb m
  · refine ⟨_,Set.mem_add.mpr ⟨x,hx,c,hc,rfl⟩,_,l (Set.mem_add.mpr ⟨y,hy,d,hd,rfl⟩),.inl ?_⟩
    rw [add_sub_add_comm,e,add_sub_add_comm a]
  · refine ⟨_,Set.mem_add.mpr ⟨x,hx,d,hd,rfl⟩,_,l (Set.mem_add.mpr ⟨y,hy,c,hc,rfl⟩),.inr ?_⟩
    rw [add_sub_add_comm,e,add_sub_add_comm b]

end Mettapedia.Combinatorics.WitnessRigidity.SumFactor
