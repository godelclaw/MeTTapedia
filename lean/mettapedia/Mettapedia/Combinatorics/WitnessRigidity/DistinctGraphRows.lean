import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphSparse

/-!
# Counting row functions with and without padding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (a b : ℕ)

theorem transport {X Y U W : Type*} [Fintype U] [Fintype X]
    (R : X → Y → Prop) (T : U → W → Prop)
    (i : U → X) (j : W → Y) (ii : Function.Surjective i) (jj : Function.Surjective j)
    (agree : ∀ u w, T u w ↔ R (i u) (j w)) :
    distinct T = distinct R := by
  let f := fun (r : Y → Prop) w => r (j w)
  have eq : rows T = (rows R).image f := by
    ext r
    constructor
    · intro hr
      obtain ⟨u,⟨w,hit⟩,rfl⟩ := mem_rows.mp hr
      exact mem_image.mpr ⟨R (i u),mem_rows.mpr ⟨_,⟨_,(agree u w).mp hit⟩,rfl⟩,
        funext fun v => propext (agree u v).symm⟩
    intro hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨x,⟨y,hit⟩,rfl⟩ := mem_rows.mp hz
    obtain ⟨u,rfl⟩ := ii x
    obtain ⟨w,rfl⟩ := jj y
    exact mem_rows.mpr ⟨u,⟨w,(agree u w).mpr hit⟩,funext fun v => propext (agree u v)⟩
  have inj : Function.Injective f := by
    intro r s e
    funext y
    obtain ⟨w,rfl⟩ := jj y
    exact congrFun e w
  unfold distinct
  rw [eq,card_image_of_injective _ inj]

theorem complete_iff {X Y : Type*} [Fintype X] (R : X → Y → Prop) :
    distinct R = Fintype.card X ↔
      (∀ x, ∃ y, R x y) ∧ Function.Injective R := by
  let valid := univ.filter (fun x => ∃ y, R x y)
  rw [← card_univ]
  change (valid.image R).card = _ ↔ _
  constructor
  · intro eq
    have le := card_image_le (s := valid) (f := R)
    have all : valid = univ := eq_of_subset_of_card_le (subset_univ _) (eq.ge.trans le)
    have inj := card_image_iff.mp (show (valid.image R).card = valid.card by
      rwa [all] at eq ⊢)
    rw [all] at inj
    exact ⟨fun x => (mem_filter.mp (show x ∈ valid by simp [all])).2,
      fun _ _ e => inj (mem_univ _) (mem_univ _) e⟩
  rintro ⟨live,inj⟩
  have all : valid = univ :=
    eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,live x⟩
  rw [all,card_image_of_injective _ inj]

theorem count_eq : (corona E sym irr a b).count = distinct (Row E) :=
  transport (Row E) (corona E sym irr a b).relation (trim (a := a)) (trim (a := b))
    (fun x => ⟨pad a x,rfl⟩) (fun y => ⟨pad b y,rfl⟩) (corona_row E sym irr a b)

theorem test_univ {U : Type*} [Fintype U] {E : U → U → Prop} (x y : U → Colour) : Test E univ x y ↔ Row E x y := by
  simp [Test,Legal,Avoid,Profile.Row,Proper]

theorem maximum_iff :
    (corona E sym irr a b).count = 3^Fintype.card V ↔ Exact E univ := by
  have size : Fintype.card (V → Colour) = 3^Fintype.card V := by simp [Colour]
  rw [count_eq,← size,complete_iff]
  constructor
  · rintro ⟨live,inj⟩
    refine ⟨?_,?_⟩
    · intro x
      obtain ⟨y,hit⟩ := live x
      exact ⟨y,(test_univ _ _).mpr hit⟩
    intro x z same i _
    have e : x = z := inj (funext fun y =>
      propext ((test_univ _ _).symm.trans ((same y).trans (test_univ _ _))))
    exact congrFun e i
  intro full
  constructor
  · intro x
    obtain ⟨y,hy⟩ := full.live x
    exact ⟨y,(test_univ _ _).mp hy⟩
  intro x z eq
  have same := full.separate x z fun y => by rw [test_univ,test_univ,eq]
  exact funext fun i => same i (mem_univ i)

theorem Sparse.maximum (h : Sparse E) (bip : Bipartite E) :
    (corona E sym irr a b).count = 3^Fintype.card V :=
  (maximum_iff sym irr a b).mpr (h.exact sym irr bip _)

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
