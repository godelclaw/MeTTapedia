import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutView

/-!
# Certificate sizes for unions and for successful witness isolation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

/-- The selected branch may depend on the input. It travels with the message. -/
theorem view_union [Fintype J] {B : J → Bits I → Prop} {c : J → ℕ}
    (h : ∀ j, View U (B j) (B j) (c j))
    (hf : ∀ x, P x ↔ ∃ j, B j x) :
    View U P P (∑ j, c j) := by
  choose msg hm using h
  let code (x : Subtype P) (s : Σ j, Fin (c j)) :=
    ∃ hp : B s.1 x.val, msg s.1 ⟨x.val,hp⟩ = s.2
  have hc (x : Subtype P) : ∃ s, code x s := by
    obtain ⟨j,hj⟩ := (hf x.val).mp x.property
    exact ⟨⟨j,msg j ⟨x.val,hj⟩⟩,hj,rfl⟩
  choose g hg using hc
  refine view_of_finite g (by simp [Fintype.card_sigma]) ?_
  intro x z he
  have hx := hg x
  rw [he] at hx
  obtain ⟨ha,ha'⟩ := hx
  obtain ⟨hb,hb'⟩ := hg z
  exact iff_of_true ((hf _).mpr ⟨(g z).1,
    (hm _ ⟨_,ha⟩ ⟨_,hb⟩ (ha'.trans hb'.symm)).mpr hb⟩) z.property

theorem success_congr {P Q : Y → Prop} {k : K}
    (h : ∀ y ∈ F k, P y ↔ Q y) : Success P F k ↔ Success Q F k := by
  have hh : (fun y => P y ∧ y ∈ F k) = (fun y => Q y ∧ y ∈ F k) := by
    ext y
    by_cases hy : y ∈ F k
    · simp [hy,h y hy]
    simp [hy]
  exact congrArg ExistsUnique hh |> Iff.of_eq

theorem view_column {k : K} {c : Y → ℕ}
    (h : ∀ y ∈ F k, View U A (fun x => R x y) (c y)) :
    View U A (fun x => Success (R x) F k) (∏ y ∈ F k, c y) := by
  rw [← prod_attach]
  apply view_pi (B := fun y : ↥(F k) => fun x => R x y.val)
    (c := fun y => c y.val) (fun y => h y.val y.property)
  exact fun _ _ he => success_congr (fun y hy => he ⟨y,hy⟩)

theorem view_decode [Fintype K] {c : Y → ℕ} {yes : K → Prop}
    (hd : Decodes (fun x => Success (R x) F) yes P)
    (hv : ∀ x, P x → ∃ k, Success (R x) F k)
    (h : ∀ y, View U P (fun x => R x y) (c y)) :
    View U P P (∑ k : ↥(univ.filter yes), ∏ y ∈ F k.val, c y) := by
  apply view_union (B := fun k : ↥(univ.filter yes) => fun x => Success (R x) F k.val)
  · intro k
    apply view_column
    exact fun y _ => (h y).restrict
      (fun x hs => (hd x k.val hs).mp (mem_filter.mp k.property).2)
  intro x
  constructor
  · intro hp
    obtain ⟨k,hk⟩ := hv x hp
    exact ⟨⟨k,mem_filter.mpr ⟨mem_univ _,(hd x k hk).mpr hp⟩⟩,hk⟩
  rintro ⟨k,hk⟩
  exact (hd x k.val hk).mp (mem_filter.mp k.property).2

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
