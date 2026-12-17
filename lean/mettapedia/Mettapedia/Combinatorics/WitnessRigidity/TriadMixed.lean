import Mettapedia.Combinatorics.WitnessRigidity.TriadSeparate

/-!
# A dimension bound from mixed terms of small image

The bound uses four letters per site, soundness on subset sums of
their forbidden differences and an output subspace containing all
mixed terms between sites.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y}
variable {I Z : Type*} [AddCommGroup Z] [Module F Z]
variable [Module.Finite F X] [Module.Finite F Y] [Module.Finite F Z] [DecidableEq I]

omit [Module F X] [Module.Finite F X] [Module.Finite F Y] in
theorem projected (U : Submodule F Y) (x y : X) :
    polar (fun t => U.mkQ (q t)) x y = 0 ↔ polar q x y ∈ U := by
  rw [← Submodule.Quotient.mk_eq_zero U]
  change _ ↔ U.mkQ (polar q x y) = 0
  simp only [polar,map_sub]

theorem mixed (h : Quadratic q) (z : q 0 = 0) (U : Submodule F Y) (up : Z →ₗ[F] X)
    (s : Finset I) (f : I → Four X)
    (vert : ∀ i, ∃ a b, up a = (f i).s ∧ up b = (f i).r)
    (ok : ∀ i ∈ s, ∀ x, (f i).mem x → q x = 0)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, (f i).mem x →
      ∀ y, (f j).mem y → polar q x y ∈ U)
    (reject : ∀ t : Finset I, t ⊆ s → q (∑ i ∈ t, (f i).v) = 0 → t = ∅) :
    #s ≤ finrank F Z + finrank F U * 4 := by
  classical
  let g (x : X) := U.mkQ (q x)
  have qg : Quadratic g := compose h (map_add U.mkQ)
  have gz : g 0 = 0 := by simp [g,z]
  have edge (i : I) (a : i ∈ s) (j : I) (b : j ∈ s) (n : i ≠ j) :
      ∀ x, (f i).mem x → ∀ y, (f j).mem y → polar g x y = 0 :=
    fun x u y v => (projected U ..).mpr (off i a j b n x u y v)
  let A := s.filter (fun i => g (f i).v ≠ 0)
  let B := s.filter (fun i => ¬g (f i).v ≠ 0)
  have live : #A ≤ finrank F Z := by
    rw [← Fintype.card_coe]
    apply separate qg gz up (fun i : A => f i) (fun i => vert i)
    · intro i x t; simp [g,ok _ (mem_filter.mp i.property).1 _ t]
    · intro i j ne
      exact edge _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1
        (fun e => ne (Subtype.ext e))
    exact fun i => (mem_filter.mp i.property).2
  have rest : #B ≤ finrank F U * 4 := by
    rw [← Fintype.card_coe]
    apply limited h z (fun i : B => (f i).v) U
    · exact fun i => (Submodule.Quotient.mk_eq_zero U).mp
        (not_not.mp (mem_filter.mp i.property).2)
    · intro i j ne
      exact (projected U ..).mp (rows qg
        (edge _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1
          (fun e => ne (Subtype.ext e))) _ (.inl rfl)).1
    intro t a
    have r := reject (t.image Subtype.val) (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp j.property).1) (by
        rw [sum_image (fun _ _ _ _ e => Subtype.ext e)]
        exact a)
    exact image_eq_empty.mp r
  have count : #A + #B = #s := card_filter_add_card_filter_not ..
  omega

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
