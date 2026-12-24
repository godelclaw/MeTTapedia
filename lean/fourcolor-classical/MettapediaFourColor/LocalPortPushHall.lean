import MettapediaFourColor.LocalPortPushRotate

/-!
# Aligning all four names on a cut

An entry (a,b) is forbidden if the inside supplies a and the
outside supplies b on some crossing edge. Hall's marriage theorem
gives an exact test involving only the sixteen entries. All the
entries use the same two fields on the original vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Push
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {x y u v : W}

def Block (B : Ink → Ink → Prop) : Prop :=
  ∃ A C : Finset Ink, A.card + C.card = 5 ∧ ∀ a ∈ A, ∀ b ∈ C, B a b

def Table (G : SimpleGraph W) (p q : W → Ink) (S : W → Prop) (a b : Ink) :=
  ∃ i j, S i ∧ ¬S j ∧ G.Adj i j ∧ q i = a ∧ p j = b

theorem align (B : Ink → Ink → Prop) :
    (∃ σ : Ink ≃ Ink, ∀ a, ¬B a (σ a)) ↔ ¬Block B := by
  classical
  have four : (Finset.univ : Finset Ink).card = 4 := by decide +kernel
  constructor
  · rintro ⟨σ,ok⟩ ⟨A,C,size,all⟩
    have sub : A.image σ ⊆ Finset.univ \ C := by
      intro b mb
      obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp mb
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ok a (all a ma _ h)⟩
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ σ.injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ C),four] at this
    have bound := Finset.card_le_card (Finset.subset_univ C)
    omega
  intro no
  let allowed (a : Ink) := Finset.univ.filter fun b => ¬ B a b
  have hall (A : Finset Ink) : A.card ≤ (A.biUnion allowed).card := by
    by_contra! less
    have bound := Finset.card_le_card (Finset.subset_univ A)
    have enough : 5 - A.card ≤ (Finset.univ \ A.biUnion allowed).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),four]
      omega
    obtain ⟨C,sub,size⟩ := Finset.exists_subset_card_eq enough
    apply no
    refine ⟨A,C,by omega,?_⟩
    intro a ma b mb
    by_contra ok
    apply (Finset.mem_sdiff.mp (sub mb)).2
    exact Finset.mem_biUnion.mpr ⟨a,ma,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩⟩
  obtain ⟨σ,inj,h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),
    fun a => (Finset.mem_filter.mp (h a)).2⟩

def splice (S : W → Prop) (p q : W → Ink) (σ : Ink ≃ Ink) (i : W) :=
  if S i then σ (q i) else p i

theorem cut_iff (d : Defect G x y p) (e : Defect G u v q) {S : W → Prop}
    (inside : S x) (outside : ¬S u) :
    (∃ σ, Vertex.Proper G (splice S p q σ)) ↔ ¬Block (Table G p q S) := by
  rw [← align]
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ,?_⟩
    rintro a ⟨i,j,hi,hj,ij,rfl,t⟩
    exact h ij (by simp [splice,hi,hj,t])
  rintro ⟨σ,h⟩
  refine ⟨σ,?_⟩
  intro i j ij
  unfold splice
  split_ifs with a b b
  · intro eq
    rcases e.2 ij (σ.injective eq) with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact outside a
    exact outside b
  · exact fun eq => h _ ⟨i,j,a,b,ij,rfl,eq.symm⟩
  · exact fun eq => h _ ⟨j,i,b,a,ij.symm,rfl,eq⟩
  intro eq
  rcases d.2 ij eq with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact a inside
  exact b inside

theorem separation (d : Defect G x y p) (e : Defect G u v q) :
    (∃ σ : Ink ≃ Ink, ¬ From G p (σ ∘ q) x u) ↔
      ∃ S : W → Prop, S x ∧ ¬S u ∧ ¬Block (Table G p q S) := by
  constructor
  · rintro ⟨σ,miss⟩
    refine ⟨From G p (σ ∘ q) x,.refl,miss,(align _).mp ⟨σ,?_⟩⟩
    rintro a ⟨i,j,hi,hj,ij,rfl,h⟩
    exact hj (Relation.ReflTransGen.tail hi ⟨ij,h.symm⟩)
  rintro ⟨S,hx,hu,ok⟩
  obtain ⟨σ,proper⟩ := (cut_iff d e hx hu).mpr ok
  refine ⟨σ,fun path => hu (inside hx ?_ path)⟩
  intro i j hi ij h
  by_contra hj
  apply proper ij
  simpa [splice,hi,hj] using h

end
end FourColor.Augment.Local.Port.Dual.Moment.Push
