import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftPartner

/-!
# Total variation after a randomized reading with an exact decoder
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
variable {X Y R T Z : Type*} [Fintype X] [Fintype Y] [Fintype R]
variable {p : X → ℝ} {q : Y → ℝ} {u : R → ℝ}
variable {a : X → T} {b : Y → T} {F : X → R → Z} {G : Y → R → Z}
theorem bit_upper (hu : Law u) (P : R → Prop) : mean u (JointTest.bit P) ≤ 1 := by
  rw [← mean_const hu 1]
  apply mean_mono hu.nn
  intro r
  by_cases h : P r <;> simp [JointTest.bit,h]

theorem channel (hp : Law p) (hq : Law q) (hu : Law u)
    (h : ∀ x y, a x = b y → Equal u u (F x) (G y)) :
    gap (tensor p u) (tensor q u) (Function.uncurry F) (Function.uncurry G) ≤ gap p q a b := by
  let P := (surplus (tensor p u) (tensor q u) (Function.uncurry F)
    (Function.uncurry G))
  let B := JointTest.bit P
  obtain ⟨π,hπ,hm⟩ := maximal hp hq a b
  rw [← gap_eq (tensor_law hp hu).nn (tensor_law hq hu).nn,tensor_mean,tensor_mean,
    ← hπ.left,← hπ.right,← mean_sub,← hm]
  apply mean_mono hπ.nn
  rintro ⟨x,y⟩
  change mean u (B ∘ F x) - mean u (B ∘ G y) ≤ JointTest.bit (fun z : X × Y => a z.1 ≠ b z.2) (x,y)
  unfold JointTest.bit
  by_cases he : a x = b y
  · rw [equal_mean hu.nn hu.nn (h x y he),sub_self,ite_eq_right (not_not.mpr he)]
  rw [ite_eq_left he]
  exact (sub_le_self _ (bit_nonneg hu.nn (P ∘ G y))).trans (bit_upper hu (P ∘ F x))

theorem projection (hp : Law p) (hq : Law q) {c : X → Z} {d : Y → Z}
    (h : ∀ x y, c x = d y → a x = b y) : gap p q a b ≤ gap p q c d := by
  obtain ⟨π,hπ,hm⟩ := maximal hp hq c d
  rw [← hm]
  apply (gap_lower hπ a b).trans
  apply mean_mono hπ.nn
  rintro ⟨x,y⟩
  by_cases he : c x = d y
  · simp [JointTest.bit,he,h x y he]
  by_cases ha : a x = b y <;> simp [JointTest.bit,he,ha]

theorem exact (hp : Law p) (hq : Law q) (hu : Law u)
    (h : ∀ x y, a x = b y → Equal u u (F x) (G y))
    (hr : ∀ x y i j, F x i = G y j → a x = b y) :
    gap (tensor p u) (tensor q u) (Function.uncurry F) (Function.uncurry G) = gap p q a b := by
  refine le_antisymm (channel hp hq hu h) ?_
  have hi := projection (tensor_law hp hu) (tensor_law hq hu)
    (a := a ∘ Prod.fst) (b := b ∘ Prod.fst)
    (c := Function.uncurry F) (d := Function.uncurry G)
    (fun x y he => hr _ _ _ _ he)
  apply le_trans _ hi
  have hh := event_le (tensor_law hp hu).nn (tensor_law hq hu).nn
    (a ∘ Prod.fst) (b ∘ Prod.fst) (surplus p q a b)
  rw [← gap_eq hp.nn hq.nn]
  rw [tensor_mean,tensor_mean] at hh
  simp only [Function.comp_apply,mean_const hu] at hh
  exact hh

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
