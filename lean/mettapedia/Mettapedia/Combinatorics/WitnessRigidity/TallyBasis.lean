import Mettapedia.Combinatorics.WitnessRigidity.TallyProduct

/-!
# Completing the primary axes to a basis

The number of extra derivative axes is exactly the excess rank.
They cannot displace any hidden direction, since the latter columns
are zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

def join (f h : I → Y) (D : Finset I) : I ⊕ ↥D → Y :=
  Sum.elim f (fun i => h i.val)

theorem complete {f : I → Y} (a : LinearIndependent F f) (h : I → Y) :
    ∃ D : Finset I, LinearIndependent F (join f h D) ∧
      finrank F (Submodule.span F (Set.range (Sum.elim f h))) = Fintype.card I + D.card := by
  classical
  let v : I ⊕ I → Y := Sum.elim f h
  have t : LinearIndepOn F v (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective v).mpr a
  let E := t.extend (Set.subset_univ _)
  let D := univ.filter (fun i : I => Sum.inr i ∈ E)
  let ι := Sum.map (id : I → I) (fun i : ↥D => i.val)
  have e : Set.range ι = E := by
    ext x
    cases x with
    | inl i =>
      exact iff_of_true ⟨Sum.inl i,rfl⟩ (t.subset_extend _ ⟨i,rfl⟩)
    | inr i =>
      constructor
      · rintro ⟨j,p⟩
        rw [← p]
        cases j with
        | inl => exact t.subset_extend _ ⟨_,rfl⟩
        | inr j => exact (mem_filter.mp j.property).2
      · intro p
        exact ⟨Sum.inr ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩⟩,rfl⟩
  have inj : Function.Injective ι := Function.injective_id.sumMap Subtype.val_injective
  have k : LinearIndependent F (v ∘ ι) := by
    apply (linearIndepOn_range_iff inj v).mp
    rw [e]
    exact t.linearIndepOn_extend _
  have s : v ∘ ι = join f h D := by funext x; cases x <;> rfl
  refine ⟨D,s ▸ k,?_⟩
  have r := finrank_span_eq_card k
  rw [Set.range_comp,e,t.span_image_extend_eq_span_image,Set.image_univ,
    Fintype.card_sum,Fintype.card_coe] at r
  exact r

variable [DecidableEq I]

def first (J : Word I →ₗ[F] Y) (c : Word I) (b : I → Bool) (i : I) := J (dir c (b i) i)

def second (J : Word I →ₗ[F] Y) (c : Word I) (b : I → Bool) (i : I) := J (spare c b i)

theorem choose_axes (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (g : signs c) :
    ∃ b, LinearIndependent F (first (jacobian L B c) c b) := by
  obtain ⟨b,h⟩ := primary d L B sep g
  refine ⟨b,Fintype.linearIndependent_iff.mpr fun r t i => ?_⟩
  have e : jacobian L B c (step c b r 0) = jacobian L B c (step c b 0 0) := by
    simpa [first,step,map_sum] using t
  exact congrFun (h e) i

end Mettapedia.Combinatorics.WitnessRigidity.Tally
