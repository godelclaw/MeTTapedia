import MettapediaFourColor.LocalPortRegionMany
import MettapediaFourColor.LocalPortContactDarts
import MettapediaFourColor.LocalContactSupply

/-!
# Seven arbitrary demands at short contacts

At least three distinct contacts retain a choice meeting all seven
demands, even if the pair of partners is supplied after selecting
the edge. No bound on the lengths of the demanded boundaries is used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
open GoertzelV24OrbitFaceCyclicOrder

variable {ι : Type}

def Robust (K : SimpleGraph V) {D : Data K} (P : ι → Face D → Ink) (e : Sym2 V) :=
  ∀ (d : K.Dart) F H, d.edge = e → Partner K F H d.fst d.snd →
    (∀ i, Hits D F (P i)) ∨ (∀ i, Hits D H (P i))

include sphere g in
theorem robust_bound [Fintype ι] (P : ι → Face D → Ink) (tests : ∀ i, Demand D (P i))
    (E : Finset (Sym2 V)) :
    E.card ≤ (E.filter (Robust K P)).card + (Fintype.card ι).choose 2 := by
  have b : (E.filter fun e => ¬Robust K P e).card ≤ (Fintype.card ι).choose 2 := by
    apply bound_pairs P
    intro e he
    have u := (Finset.mem_filter.mp he).2
    unfold Robust at u
    push Not at u
    obtain ⟨d,F,H,rfl,t,a,b⟩ := u
    exact ((alternative sphere g tests d t).resolve_left (not_forall.mpr a)).resolve_left
      (not_forall.mpr b)
  exact (Finset.card_filter_add_card_filter_not (s := E) (Robust K P)).symm.le.trans
    (Nat.add_le_add_left b _)

def contacts (D : Data K) : Finset (Sym2 V) :=
  (Finset.univ.filter fun d : K.Dart => ShortFaces.short D.toRotationSystem d).image Dart.edge

include sphere g in
theorem contact_bound : 24 ≤ (contacts D).card := by
  let R := D.toRotationSystem
  let S := Finset.univ.filter fun d : K.Dart => ShortFaces.short R d
  have lo : 47 ≤ S.card := ShortFaces.short_darts R sphere (Contact.girth D sphere g)
  have hi : S.card ≤ 2 * (S.image Dart.edge).card := by
    rw [Finset.card_eq_sum_card_image Dart.edge S]
    have eq : 2 * (S.image Dart.edge).card = ∑ _ ∈ S.image Dart.edge, (2 : ℕ) := by
      simp [mul_comm]
    rw [eq]
    apply Finset.sum_le_sum
    intro e h
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
    have sub : S.filter (fun a => a.edge = d.edge) ⊆ {d,d.symm} := by
      intro a t
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact (dart_edge_eq_iff _ _).mp (Finset.mem_filter.mp t).2
    apply (Finset.card_le_card sub).trans
    by_cases q : d = d.symm
    · rw [← q]; simp
    exact (Finset.card_pair q).le
  change 24 ≤ (S.image Dart.edge).card
  omega

include sphere g in
theorem seven (P : Fin 7 → Face D → Ink) (tests : ∀ i, Demand D (P i)) :
    3 ≤ ((contacts D).filter (Robust K P)).card := by
  have lo := contact_bound sphere g
  have hi := robust_bound sphere g P tests (contacts D)
  rw [show (Fintype.card (Fin 7)).choose 2 = 21 by decide +kernel] at hi
  omega


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
