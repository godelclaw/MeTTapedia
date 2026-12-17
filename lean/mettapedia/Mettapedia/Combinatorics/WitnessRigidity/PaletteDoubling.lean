import Mettapedia.Combinatorics.WitnessRigidity.PaletteSections

/-!
# A doubling step for a binary scalar observation
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

def Floor (Y : Type*) [AddCommGroup Y] (n k : ℕ) :=
  ∀ (I : Type) [Fintype I], Fintype.card I = n → ∀ P : Input I → Y,
    Quadratic P → Separating P → k ≤ (P '' legal I).ncard

variable {I : Type} {Y : Type*} [AddCommGroup Y] {P : Input I → Y}
  {q : Input I → F}

omit [AddCommGroup Y] in
theorem finite_image [Fintype I] (P : Input I → Y) : (P '' legal I).Finite := by
  classical
  exact (Set.toFinite _).image _

omit [AddCommGroup Y] in
theorem section_separates [DecidableEq I] {i : I} {v : Input I}
    (s : Separating P) (u : OnSite i v) (q : Input I → F) (t : F) :
    Separating (P ∘ sectionAt q i v t) := by
  intro p r e hp
  exact (section_valid u r t (q := q)).mp
    (s _ _ e ((section_valid u p t (q := q)).mpr hp))

theorem rest_card [Fintype I] [DecidableEq I] (i : I) :
    Fintype.card (Rest i) = Fintype.card I - 1 := by
  unfold Rest
  rw [Fintype.card_subtype_compl (fun j => j = i)]
  simp

theorem doubling [Fintype I] {k : ℕ} (prev : Floor Y (Fintype.card I - 1) k)
    (h : Quadratic P) (s : Separating P) (test : Quadratic q)
    (visible : ∀ a b, P a = P b → q a = q b)
    {c : F} (b : ∀ p ∈ legal I, q p ≠ c) (live : ∃ p ∈ legal I, q p ≠ q 0) :
    k+k ≤ (P '' legal I).ncard := by
  classical
  obtain ⟨i,v,u,a⟩ := active_site test b live
  let A (t : F) := (P ∘ sectionAt q i v t) '' legal (Rest i)
  have f (t : F) : k ≤ (A t).ncard :=
    prev _ (rest_card i) (P ∘ sectionAt q i v t) (quad_pre (g := sectionAt q i v t) (f := P) h (section_affine test i v t)) (section_separates s u q t)
  have g (t : F) : A t ⊆ P '' legal I :=
    Set.image_subset_iff.mpr fun p hp => ⟨_,(section_valid u p t (q := q)).mpr hp,rfl⟩
  have dis : Disjoint (A 0) (A 1) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p,hp,rfl⟩ ⟨r,hr,e⟩
    have d := visible _ _ e
    rw [section_value test b u a hr,section_value test b u a hp] at d
    exact a (by simpa using d)
  have l := Set.ncard_le_ncard (Set.union_subset (g 0) (g 1)) (finite_image P)
  rw [Set.ncard_union_eq dis ((finite_image P).subset (g 0))
    ((finite_image P).subset (g 1))] at l
  exact le_trans (Nat.add_le_add (f 0) (f 1)) l

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
