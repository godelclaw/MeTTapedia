import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportHall

/-!
# Restriction to positive support and integrality on uniform populations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {d : X → Y → ℝ}

theorem inherits (hj : Joint p q π) (hb : Best p q π d)
    {s : Finset (X × Y)} (hs : s.Nonempty) (h : Single s) (hw : Within s π) :
    Best (mark (rows s)) (mark (cols s)) (mark s) d := by
  obtain ⟨z,hz,hm⟩ := exists_min_image s π hs
  have ht := hw z hz
  have hh : ∀ w, π z * mark s w ≤ π w := by
    intro w
    by_cases h' : w ∈ s
    · simpa [mark,h'] using hm w h'
    simp [mark,h',hj.nn w]
  have hr := sub_joint hj h.joint hh
  intro ρ hρ
  have hk := combine hr (scale hρ ht.le)
  simp only [sub_add_cancel] at hk
  have hle := hb _ hk
  rw [cost_add,cost_sub,cost_scale,cost_scale] at hle
  exact le_of_mul_le_mul_left (by linarith) ht

theorem assignment {s : Finset X} {t : Finset Y} (hs : s.Nonempty)
    (hc : s.card = t.card) (d : X → Y → ℝ) :
    ∃ a : Finset (X × Y), Single a ∧ rows a = s ∧ cols a = t ∧
      (s.card : ℝ) * value (uniform s) (uniform t) d = cost (mark a) d := by
  have ht : t.Nonempty := card_pos.mp (hc ▸ card_pos.mpr hs)
  have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  obtain ⟨π,hπ,hb⟩ := attains (uniform_law hs) (uniform_law ht) d
  have hπ' := scale hπ hn.le
  have hh : (s.card : ℝ) • uniform t = mark t := by rw [hc,uniform_scale _ ht]
  rw [uniform_scale _ hs,hh] at hπ'
  obtain ⟨a,ha,hr,hl,hw⟩ := matching hπ' hc
  have he : a.card = s.card := ha.1.symm.trans (congrArg card hr)
  have hw' : Within a π :=
    fun z hz => pos_of_mul_pos_right (hw z hz) hn.le
  have hbest := inherits hπ hb (card_pos.mp (he.symm ▸ card_pos.mpr hs)) ha hw'
  rw [hr,hl] at hbest
  refine ⟨a,ha,hr,hl,le_antisymm ?_ ?_⟩
  · have hj := scale ha.joint (a := (s.card : ℝ)⁻¹) (by positivity)
    rw [hr,hl] at hj
    have ht' : (s.card : ℝ)⁻¹ • mark t = uniform t := by rw [hc]; rfl
    rw [ht'] at hj
    have hi := value_le (uniform_law hs) (uniform_law ht) hj d
    rw [cost_scale] at hi
    exact (le_inv_mul_iff₀ hn).mp hi
  rw [hb.value_eq hπ,← cost_scale]
  exact hbest _ hπ'


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
