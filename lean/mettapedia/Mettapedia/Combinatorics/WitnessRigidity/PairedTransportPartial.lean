import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportRun

/-!
# How much an incomplete matching guarantees
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem tally_of_set (s : Finset X) : tally (fun x : s => x.val) = mark s := by
  rw [tally_inj _ Subtype.val_injective]
  congr 1
  ext; simp

omit [Fintype X] in
theorem mark_remove {s u : Finset X} (h : u ⊆ s) :
    mark u + mark (s \ u) = mark s := by
  ext z
  by_cases hz : z ∈ u
  · simp [mark,hz,h hz]
  simp [mark,hz]

theorem arbitrary_plan {s : Finset X} {t : Finset Y} (h : s.card = t.card)
    {d : X → Y → ℝ} (hd : UnitPrice d) :
    ∃ π, Joint (mark s) (mark t) π ∧ cost π d ≤ (s.card : ℝ) := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  have he := tally_joint (fun x : s => x.val) ((fun y : t => y.val) ∘ e)
  rw [tally_of_set,tally_equiv,tally_of_set] at he
  refine ⟨_,he,?_⟩
  rw [tally_cost]
  exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun x _ => (hd x.val (e x).val).2)).trans (by simp)

theorem partial_match {s u : Finset X} {t : Finset Y} (hs : s.Nonempty)
    (ht : s.card = t.card) (hu : u ⊆ s) (f : X ≃ Y) (hv : u.image f ⊆ t)
    {d : X → Y → ℝ} (hd : UnitPrice d) (he : ∀ x ∈ u, d x (f x) = 0) :
    (s.card : ℝ) * value (uniform s) (uniform t) d ≤ s.card - (u.card : ℝ) := by
  have hn := card_pos.mpr hs
  have hp := uniform_law hs
  have hq := uniform_law (card_pos.mp (ht ▸ hn : 0 < t.card))
  have hk : (s \ u).card = (t \ u.image f).card := by
    rw [card_sdiff_of_subset hu,card_sdiff_of_subset hv,card_image_of_injective _ f.injective,ht]
  obtain ⟨π,hπ,hb⟩ := arbitrary_plan hk hd
  let g (x : u) := f x
  have hg : tally g = mark (u.image f) := by
    rw [tally_inj g (fun x y h => Subtype.ext (f.injective h))]
    congr 1
    ext z; simp [g]
  have hj := tally_joint (fun x : u => x.val) g
  rw [tally_of_set,hg] at hj
  have hc := combine hj hπ
  rw [mark_remove hu,mark_remove hv] at hc
  have hr := scale hc (a := (s.card : ℝ)⁻¹) (by positivity)
  have heq : (s.card : ℝ)⁻¹ • mark t = uniform t := by rw [ht]; rfl
  rw [heq] at hr
  have hh := value_le hp hq hr d
  rw [cost_scale,cost_add,tally_cost,sum_eq_zero (fun x _ => he x.val x.property),zero_add] at hh
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hb
  exact ((le_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < s.card)).mp hh).trans hb

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
