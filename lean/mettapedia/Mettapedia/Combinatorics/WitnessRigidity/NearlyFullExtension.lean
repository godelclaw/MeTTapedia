import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeRank
import Mettapedia.Combinatorics.WitnessRigidity.BranchCountTransfer

/-!
# Adding isolated right vertices with matching left leaves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

variable (i : ℕ)

theorem split_count (P : (V → Colour) → Prop) (Q : (V ⊕ Fin i → Colour) → Prop)
    (test : ∀ x, Q x ↔ P (x ∘ inl)) : hits Q = hits P * 3^i := by
  let f := fun (x : V → Colour) (z : Fin i → Colour) => Sum.elim x z
  have eq : univ.filter Q =
      ((univ.filter P) ×ˢ (univ : Finset (Fin i → Colour))).image
        (fun p => f p.1 p.2) := by
    ext x
    rw [mem_filter,test]
    constructor
    · intro ok
      refine mem_image.mpr ⟨(x ∘ inl,x ∘ inr),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok.2⟩,mem_univ _⟩,?_⟩
      funext v
      cases v <;> rfl
    intro ok
    obtain ⟨⟨y,z⟩,mem,rfl⟩ := mem_image.mp ok
    exact ⟨mem_univ _,(mem_filter.mp (mem_product.mp mem).1).2⟩
  have inj : Function.Injective (fun p : (V → Colour) × (Fin i → Colour) => f p.1 p.2) := by
    intro x z same
    exact Prod.ext (funext fun j => congrFun same (inl j))
      (funext fun j => congrFun same (inr j))
  unfold hits
  rw [eq,card_image_of_injective _ inj,card_product,card_univ]
  simp [Colour]

variable (sym : Std.Symm E) (irr : ∀ v, ¬E v v)

theorem proper_count :
    hits (Proper (corona E sym irr 0 i).right) = hits (Proper E) * 3^i := by
  suffices counts : ∀ x : V ⊕ Fin i → Colour,
      Proper (corona E sym irr 0 i).right x ↔ Proper E (x ∘ inl) by
    convert split_count (V := V) i (Proper E) (Proper (corona E sym irr 0 i).right) counts using 2 <;> rfl
  intro x
  constructor
  · intro proper u v e
    exact proper (inl u) (inl v) e
  intro proper
  rintro (u|u) (v|v) e <;> first | exact False.elim e | exact proper u v e

theorem extend (x : V ⊕ Fin i → Colour) (y : V → Colour) (z : Fin i → Colour)
    (test : Row E (x ∘ inl) y) (ok : ∀ j, z j ≠ x (inr j)) :
    Row (corona E sym irr 0 i).right x (Sum.elim y z) := by
  constructor
  · rintro (u|u) (v|v) e <;> first | exact False.elim e | exact test.1 u v e
  rintro (u|v)
  · exact test.2 u
  exact ok v

theorem full_count [Nonempty V] :
    hits (Full (corona E sym irr 0 i).right) = hits (Full E) * 3^i := by
  suffices counts : ∀ x : V ⊕ Fin i → Colour,
      Full (corona E sym irr 0 i).right x ↔ Full E (x ∘ inl) by
    convert split_count (V := V) i (Full E) (Full (corona E sym irr 0 i).right) counts using 2 <;> rfl
  intro x
  constructor
  · intro full v c ne
    obtain ⟨y,hit,e⟩ := full (inl v) c ne
    exact ⟨y ∘ inl,⟨fun u v g => hit.1 (inl u) (inl v) g,fun u => hit.2 (inl u)⟩,e⟩
  intro full v c ne
  let z := fun j : Fin i => shade (x (inr j)) true
  have ok (j) : z j ≠ x (inr j) := (shade_range _ _).mpr ⟨_,rfl⟩
  cases v with
  | inl v =>
    obtain ⟨y,hit,e⟩ := full v c ne
    exact ⟨_,extend i sym irr x y z hit ok,e⟩
  | inr v =>
    let w := Classical.arbitrary V
    obtain ⟨y,hit,_⟩ := full w (shade (x (inl w)) true) ((shade_range _ _).mpr ⟨_,rfl⟩)
    let f := Function.update z v c
    have right (j : Fin i) : f j ≠ x (inr j) := by
      by_cases eq : j = v
      · subst j
        simpa [f]
      simpa [f,eq] using ok j
    refine ⟨_,extend i sym irr x y f hit right,?_⟩
    change f v = c
    simp [f]

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
