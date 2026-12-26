import MettapediaFourColor.LocalPortBarrierRoute

/-!
# Reading a finite rim in an arbitrary exterior

The two alternating boundary edges at each position are supplemented
by one chord or one spoke. This determines all internal adjacencies
and the exact cut size of every set of rim vertices.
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


variable {n : ℕ} {v : Fin n ↪ V} {s t c : Fin n → Fin n} {p : Fin 6 ↪ Fin n}
  {u : Fin 6 ↪ V} {E : Fin n → Finset (Fin n)}

def sides (s t c : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  if c i = i then {s i,t i} else {s i,t i,c i}

structure Figure (K : SimpleGraph V) (v : Fin n ↪ V)
    (p : Fin 6 ↪ Fin n) (u : Fin 6 ↪ V) (E : Fin n → Finset (Fin n)) : Prop where
  tips : Spokes K (rimSet v) (p.trans v) u
  internal : ∀ i j, K.Adj (v i) (v j) ↔ j ∈ E i

include g in
theorem figure (b : BoundaryPair K v s t)
    (r : Spokes K (rimSet v) (p.trans v) u)
    (chord : ∀ i, c i ≠ i → K.Adj (v i) (v (c i)))
    (diff : ∀ i, c i ≠ i → s i ≠ c i ∧ t i ≠ c i)
    (port : ∀ i, c i = i → ∃ k, p k = i) :
    Figure K v p u (sides s t c) := by
  refine ⟨r,?_⟩
  intro i j
  have a := b.left.side i
  have d := b.right.side i
  have e := v.injective.ne (b.distinct i)
  by_cases no : c i = i
  · obtain ⟨k,h⟩ := port i no
    have away (l : Fin n) : v l ≠ u k := fun he => r.away k (he ▸ on_rim v l)
    have l : K.Adj (v i) (u k) := h ▸ (show K.Adj (v (p k)) (u k) from r.edge k)
    rw [sides,ite_eq_left no,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro adj
      rcases list_three g a d l e (away _) (away _) _ adj with f|f|f
      · exact .inl (v.injective f)
      · exact .inr (v.injective f)
      exact (away _ f).elim
    rintro (rfl|rfl) <;> assumption
  have l := chord i no
  have det := diff i no
  rw [sides,ite_eq_right no,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro adj
    rcases list_three g a d l e (v.injective.ne det.1) (v.injective.ne det.2) _ adj with f|f|f
    · exact .inl (v.injective f)
    · exact .inr (.inl (v.injective f))
    exact .inr (.inr (v.injective f))
  rintro (rfl|rfl|rfl) <;> assumption

def bill (E : Fin n → Finset (Fin n)) (S : Finset (Fin n)) :=
  ∑ i ∈ S, (3 - (E i ∩ S).card)

include g in
theorem Figure.read (f : Figure K v p u E) (S : Finset (Fin n)) :
    cost K (S.image v) = bill E S := by
  rw [sum_exits,Finset.sum_image (v.injective.injOn)]
  apply Finset.sum_congr rfl
  intro i _
  have eq : K.neighborFinset (v i) ∩ S.image v = (E i ∩ S).image v := by
    ext x
    simp only [Finset.mem_inter,mem_neighborFinset,Finset.mem_image]
    constructor
    · rintro ⟨a,j,b,rfl⟩
      exact ⟨j,⟨(f.internal i j).mp a,b⟩,rfl⟩
    rintro ⟨j,⟨a,b⟩,rfl⟩
    exact ⟨(f.internal i j).mpr a,j,b,rfl⟩
  have h := Finset.card_sdiff_add_card_inter (K.neighborFinset (v i)) (S.image v)
  rw [eq,Finset.card_image_of_injective _ v.injective,degree g] at h
  omega

include g in
theorem Figure.charge (f : Figure K v p u E) (i : Fin 6) (S : Finset (Fin n))
    (avoid : p i ∉ S) : ∃ A ⊆ rimSet v, (p.trans v) i ∉ A ∧ cost K A = bill E S := by
  refine ⟨S.image v,Finset.image_mono v (Finset.subset_univ S),?_,f.read g S⟩
  intro h
  obtain ⟨j,m,e⟩ := Finset.mem_image.mp h
  exact avoid ((v.injective e : j = p i) ▸ m)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
