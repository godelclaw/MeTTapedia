import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftRoute

/-!
# A bijection preserving all readings in any given region
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {W I : Type*} (L : Layout W I) {z z' : W → Bool} {s : Finset I}
theorem one (a : W) (h : L.route a ⊆ s → z a = z' a) :
    ∃ e : Equiv.Perm (Finset (Other L a)), ∀ x, ∀ i ∈ s,
      (if hi : i ∈ L.route a then Parity.output (z a) x ((slots L a).symm ⟨i,hi⟩) else false) =
      (if hi : i ∈ L.route a then Parity.output (z' a) (e x) ((slots L a).symm ⟨i,hi⟩)
       else false) := by
  by_cases he : z a = z' a
  · exact ⟨Equiv.refl _,fun _ _ _ => by rw [he]; rfl⟩
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (mt h he)
  let u := (slots L a).symm ⟨j,hj⟩
  obtain ⟨e,he'⟩ := LocalCertificate.Blocks.partner u (z a) (z' a)
  refine ⟨e,fun x i hi => ?_⟩
  by_cases hr : i ∈ L.route a
  · have hn : (slots L a).symm ⟨i,hr⟩ ≠ u := by
      intro hx
      have hh : i = j := congrArg Subtype.val ((slots L a).symm.injective hx)
      exact hj' (hh ▸ hi)
    rw [dite_eq_left hr,dite_eq_left hr]
    exact congrFun (he' x) ⟨_,hn⟩
  simp [hr]

theorem partner (h : ∀ a, L.route a ⊆ s → z a = z' a) :
    ∃ e : Equiv.Perm (Tape L), ∀ x, ∀ i ∈ s, encode L z x i = encode L z' (e x) i := by
  choose e he using fun a => one L a (h a)
  refine ⟨Equiv.piCongrRight e,fun x i hi => ?_⟩
  funext a
  exact he a (x a) i hi

theorem necessary (x y : Tape L)
    (h : ∀ i ∈ s, encode L z x i = encode L z' y i) :
    ∀ a, L.route a ⊆ s → z a = z' a := by
  intro a ha
  have hh := decoded L (a := a) (fun i hi => h i (ha hi))
  simpa only [inverse] using hh

theorem interchange :
    (∃ x y, ∀ i ∈ s, encode L z x i = encode L z' y i) ↔
      ∀ a, L.route a ⊆ s → z a = z' a := by
  constructor
  · rintro ⟨x,y,h⟩
    exact necessary L x y h
  intro h
  obtain ⟨e,he⟩ := partner L h
  exact ⟨fun _ => ∅,_,he _⟩

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
