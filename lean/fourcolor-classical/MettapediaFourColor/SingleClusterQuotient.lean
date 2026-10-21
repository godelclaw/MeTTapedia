import MettapediaFourColor.QuotientDartGeometry

/-!
# Literal quotient of one specified connected cluster

The displayed cluster receives one label. Every other vertex retains its
own label and every edge with unequal labels survives. No colouring or
successful reconstruction is part of this operation.
-/

namespace FourColor.SingleClusterQuotient

open SimpleGraph

noncomputable section

variable {V : Type*} (K : Set V)

abbrev Vertex := Option {v : V // v ∉ K}

def quotient (v : V) : Vertex K := by
  classical
  exact if h : v ∈ K then none else some ⟨v,h⟩

theorem quotient_none (v : V) : quotient K v = none ↔ v ∈ K := by
  classical
  simp only [quotient]
  split <;> simp_all

theorem quotient_inside {v : V} (h : v ∈ K) : quotient K v = none :=
  (quotient_none K v).mpr h

theorem quotient_outside {v : V} (h : v ∉ K) : quotient K v = some ⟨v,h⟩ := by
  classical
  simp only [quotient, dite_eq_right h]

theorem single {v w : V} (live : quotient K v ≠ none)
    (same : quotient K v = quotient K w) : v = w := by
  classical
  have hv : v ∉ K := fun h => live (quotient_inside K h)
  have hw : w ∉ K := fun h => live (same.trans (quotient_inside K h))
  rw [quotient_outside K hv, quotient_outside K hw] at same
  exact congrArg Subtype.val (Option.some.inj same)

theorem quotient_eq {v w : V} : quotient K v = quotient K w ↔
    v = w ∨ v ∈ K ∧ w ∈ K := by
  classical
  constructor
  · intro same
    by_cases live : quotient K v = none
    · exact Or.inr ⟨(quotient_none K v).mp live,
        (quotient_none K w).mp (same.symm.trans live)⟩
    · exact Or.inl (single K live same)
  · rintro (rfl | ⟨hv,hw⟩)
    · rfl
    · exact (quotient_inside K hv).trans (quotient_inside K hw).symm

theorem surjective (inhabited : K.Nonempty) : Function.Surjective (quotient K) := by
  rintro (_ | v)
  · obtain ⟨v,hv⟩ := inhabited
    exact ⟨v,quotient_inside K hv⟩
  · exact ⟨v.val,quotient_outside K v.property⟩

def source (G : SimpleGraph V) : SimpleGraph (Vertex K) := G.map (quotient K)

def colourValue (a : Color) (field : V → Color) : Vertex K → Color
  | none => a
  | some v => field v.val

theorem colourValue_quotient (a : Color) (field : V → Color)
    (constant : ∀ v ∈ K, field v = a) (v : V) :
    colourValue K a field (quotient K v) = field v := by
  classical
  by_cases inside : v ∈ K
  · rw [quotient_inside K inside]
    exact (constant v inside).symm
  · rw [quotient_outside K inside]
    rfl

/-- A complete field constant on the cluster descends to the literal
quotient when all its unequal-label edges are properly coloured. -/
def colouringOfField (G : SimpleGraph V) (a : Color) (field : V → Color)
    (constant : ∀ v ∈ K, field v = a)
    (edges : ∀ v w, G.Adj v w → field v ≠ field w ∨ v ∈ K ∧ w ∈ K) :
    (source K G).Coloring Color :=
  .mk (colourValue K a field) (by
    rintro x y ⟨different,v,w,edge,hv,hw⟩ same
    rcases edges v w edge with unequal | ⟨inside_v,inside_w⟩
    · apply unequal
      have first : colourValue K a field x = field v := by
        rw [← hv]
        exact colourValue_quotient K a field constant v
      have last : colourValue K a field y = field w := by
        rw [← hw]
        exact colourValue_quotient K a field constant w
      exact first.symm.trans (same.trans last)
    · exact different (hv.symm.trans ((quotient_inside K inside_v).trans
        ((quotient_inside K inside_w).symm.trans hw))))

end
end FourColor.SingleClusterQuotient
