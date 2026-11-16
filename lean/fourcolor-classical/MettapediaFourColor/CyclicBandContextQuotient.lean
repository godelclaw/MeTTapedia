import MettapediaFourColor.CyclicBandQuotientFibres

/-!
# The exact connected-fibre quotient with a shared exterior

Every exterior vertex and edge is retained. The two band boundaries are
fixed pointwise by the geometric collapse, independently of the period
needed by the distinct colouring fold. The target graph is exactly the
nonloop quotient and all its fibres are connected.

This supplies the graph minor data. It does not yet supply a native
spherical presentation of the smaller graph from an annulus occurrence.
-/
namespace FourColor.CyclicBandContextQuotient
open SimpleGraph
variable {I X : Type*} (c : Equiv.Perm I) (H : SimpleGraph X)
  (left right : X → I → Prop)

def map (k p : ℕ) : CyclicBandContext.Vertex (k+2*p) I X →
    CyclicBandContext.Vertex k I X
  | .inl x => .inl x
  | .inr v => .inr (CyclicBandQuotient.map k p v)

theorem mapped_rel (k p : ℕ) {v w : CyclicBandContext.Vertex (k+2*p) I X}
    (edge : CyclicBandContext.rel c H left right (k+2*p) v w) :
    map k p v = map k p w ∨
      CyclicBandContext.rel c H left right k (map k p v) (map k p w) ∨
      CyclicBandContext.rel c H left right k (map k p w) (map k p v) := by
  rcases v with x | v <;> rcases w with y | w
  · exact Or.inr (Or.inl edge)
  · rcases w with ⟨r,i⟩
    rcases edge with ⟨rfl,attachment⟩ | ⟨rfl,attachment⟩
    · simp only [map,CyclicBandQuotient.first_fixed]
      exact Or.inr (Or.inl (Or.inl ⟨rfl,attachment⟩))
    · simp only [map,CyclicBandQuotient.last_fixed]
      exact Or.inr (Or.inl (Or.inr ⟨rfl,attachment⟩))
  · exact edge.elim
  · rcases CyclicBandQuotient.mapped_rel c k p edge with same | direct | reverse
    · exact Or.inl (congrArg Sum.inr same)
    · exact Or.inr (Or.inl direct)
    · exact Or.inr (Or.inr reverse)

theorem weak_map (noFixed : ∀ i, c i ≠ i) (k p : ℕ)
    {v w : CyclicBandContext.Vertex (k+2*p) I X}
    (edge : (CyclicBandContext.graph c H left right (k+2*p)).Adj v w) :
    map k p v = map k p w ∨
      (CyclicBandContext.graph c H left right k).Adj (map k p v) (map k p w) := by
  rcases edge with ⟨_,forward | backward⟩
  · rcases mapped_rel c H left right k p forward with same | direct | reverse
    · exact Or.inl same
    · exact Or.inr ⟨CyclicBandContext.rel_distinct c H left right noFixed direct,Or.inl direct⟩
    · exact Or.inr ⟨(CyclicBandContext.rel_distinct c H left right noFixed reverse).symm,
        Or.inr reverse⟩
  · rcases mapped_rel c H left right k p backward with same | direct | reverse
    · exact Or.inl same.symm
    · exact Or.inr ⟨(CyclicBandContext.rel_distinct c H left right noFixed direct).symm,
        Or.inr direct⟩
    · exact Or.inr ⟨CyclicBandContext.rel_distinct c H left right noFixed reverse,Or.inl reverse⟩

theorem rel_preimage (k p : ℕ) {v w : CyclicBandContext.Vertex k I X}
    (edge : CyclicBandContext.rel c H left right k v w) :
    ∃ a b : CyclicBandContext.Vertex (k+2*p) I X,
      CyclicBandContext.rel c H left right (k+2*p) a b ∧
        map k p a = v ∧ map k p b = w := by
  rcases v with x | v <;> rcases w with y | w
  · exact ⟨.inl x,.inl y,edge,rfl,rfl⟩
  · rcases w with ⟨r,i⟩
    rcases edge with ⟨rfl,attachment⟩ | ⟨rfl,attachment⟩
    · refine ⟨.inl x,.inr (0,i),Or.inl ⟨rfl,attachment⟩,rfl,?_⟩
      exact congrArg Sum.inr (CyclicBandQuotient.first_fixed k p i)
    · refine ⟨.inl x,.inr (Fin.last (k+2*p+1),i),Or.inr ⟨rfl,attachment⟩,rfl,?_⟩
      exact congrArg Sum.inr (CyclicBandQuotient.last_fixed k p i)
  · exact edge.elim
  · exact ⟨.inr (CyclicBandQuotient.lift k p v),.inr (CyclicBandQuotient.lift k p w),
      CyclicBandQuotient.lifted_rel c k p edge,
      congrArg Sum.inr (CyclicBandQuotient.map_lift k p v),
      congrArg Sum.inr (CyclicBandQuotient.map_lift k p w)⟩

theorem graph_map (noFixed : ∀ i, c i ≠ i) (k p : ℕ) :
    (CyclicBandContext.graph c H left right (k+2*p)).map (map k p) =
      CyclicBandContext.graph c H left right k := by
  ext v w
  constructor
  · rintro ⟨different,a,b,edge,rfl,rfl⟩
    exact (weak_map c H left right noFixed k p edge).resolve_left different
  · intro edge
    have different := edge.ne
    rcases edge with ⟨_,direct | reverse⟩
    · obtain ⟨a,b,source,ha,hb⟩ := rel_preimage c H left right k p direct
      exact ⟨different,a,b,
        ⟨CyclicBandContext.rel_distinct c H left right noFixed source,Or.inl source⟩,ha,hb⟩
    · obtain ⟨b,a,source,hb,ha⟩ := rel_preimage c H left right k p reverse
      exact ⟨different,a,b,
        ⟨(CyclicBandContext.rel_distinct c H left right noFixed source).symm,Or.inr source⟩,ha,hb⟩

abbrev fibre (k p : ℕ) (v : CyclicBandContext.Vertex k I X) :=
  (CyclicBandContext.graph c H left right (k+2*p)).induce {w | map k p w = v}

def fibreHom (k p : ℕ) (v : CyclicBandFold.Vertex k I) :
    CyclicBandQuotient.fibre c k p v →g fibre c H left right k p (.inr v) where
  toFun w := ⟨.inr w.val,congrArg Sum.inr w.property⟩
  map_rel' := by
    intro a b edge
    exact ⟨fun same => edge.ne (Subtype.ext (Sum.inr.inj same)),edge.2⟩

theorem fibre_hom_surjective (k p : ℕ) (v : CyclicBandFold.Vertex k I) :
    Function.Surjective (fibreHom c H left right k p v) := by
  rintro ⟨x,same⟩
  rcases x with x | x
  · cases same
  · exact ⟨⟨x,Sum.inr.inj same⟩,rfl⟩

theorem fibre_connected (k p : ℕ) (v : CyclicBandContext.Vertex k I X) :
    (fibre c H left right k p v).Connected := by
  rcases v with x | v
  · let root : {w : CyclicBandContext.Vertex (k+2*p) I X // map k p w = .inl x} :=
      ⟨.inl x,rfl⟩
    have unique : ∀ w : {w : CyclicBandContext.Vertex (k+2*p) I X // map k p w = .inl x},
        w = root := by
      rintro ⟨w,same⟩
      rcases w with y | y
      · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj same))
      · cases same
    exact { nonempty := ⟨root⟩
            preconnected := fun u v => by rw [unique u,unique v] }
  · exact (CyclicBandQuotient.fibre_connected c k p v).map
      (fibreHom c H left right k p v) (fibre_hom_surjective c H left right k p v)

theorem vertex_drop [Fintype I] [Fintype X] (k p : ℕ) :
    Fintype.card (CyclicBandContext.Vertex k I X) + 2*p*Fintype.card I =
      Fintype.card (CyclicBandContext.Vertex (k+2*p) I X) := by
  simp only [CyclicBandContext.Vertex,CyclicBandFold.Vertex,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin]
  ring

theorem strict_vertices [Fintype I] [Fintype X] [Nonempty I]
    (k p : ℕ) (positive : 0 < p) :
    Fintype.card (CyclicBandContext.Vertex k I X) <
      Fintype.card (CyclicBandContext.Vertex (k+2*p) I X) := by
  have count := vertex_drop (I := I) (X := X) k p
  have width : 0 < Fintype.card I := Fintype.card_pos
  have drop : 0 < 2*p*Fintype.card I := by positivity
  omega

end FourColor.CyclicBandContextQuotient
