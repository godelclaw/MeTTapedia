import MettapediaFourColor.StraightBranchMixSupply

/-!
# Every hexagon can charge its incoming unit to a five next to the eight
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Mix
open Port.Height.Flood

omit [Fintype W] in
theorem six_fee (dh : G.degree h = 6) (px : G.Adj p x)
    (adj : Relief.Passage R x h → G.degree p = 5) :
    (fee G p h : ℤ) + pass R x h ≤ if G.degree p = 5 then 6 else 0 := by
  by_cases hit : Relief.Passage R x h
  · have tall : Tall G p := ⟨_, px, hit.1.ge⟩
    have cap : Relief.invoiceAt G p h ≤ 5 := by
      unfold Relief.invoiceAt
      split_ifs <;> decide
    simp [fee, dh, tall, hit, pass, adj hit]
    omega
  by_cases five : G.degree p = 5
  · have cap : Relief.invoiceAt G p h ≤ 6 := by
      unfold Relief.invoiceAt
      split_ifs <;> decide
    simp [fee, dh, pass, hit, five]
    split <;> omega
  simp [fee, Relief.invoiceAt, dh, pass, hit, five]


omit [Fintype W] in
theorem six_total (quiet : QuietWings G) (dh : G.degree h = 6) :
    load R h = ∑ p ∈ G.neighborFinset h, ((fee G p h : ℤ) + pass R p h) := by
  apply Finset.sum_congr rfl
  intro p e
  have recv : post G p h = 0 := by
    by_contra n
    have := quiet.higher (Wide.post_push ((G.mem_neighborFinset _ _).mp e).symm n)
    omega
  have off : ¬ Relief.Passage R h p := by intro b; have := b.1; omega
  rw [cost, recv]
  simp [post, dh, pass, off]

omit [Fintype W] in
include geo in
theorem six [Finite W] (quiet : QuietWings G) (dh : G.degree h = 6) :
    load R h ≤ 6 * ((atFives G h).card : ℤ) := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, rim, _⟩ := RimAt.around geo dh hp
  have bound (i : Fin 6) :
      (fee G (r i) h : ℤ) + pass R (r (i-1)) h ≤ if G.degree (r i) = 5 then 6 else 0 := by
    have e := (rim.edge geo.triangular (i-1)).symm
    rw [sub_add_cancel] at e
    apply six_fee dh e
    intro hit
    have diff : ∀ i : Fin 6, i - 1 ≠ i + 1 := by decide
    have two := (Relief.flanking geo rim _ (diff _) hit).2
    rw [sub_add_cancel] at two
    exact two
  have count : (∑ p ∈ G.neighborFinset h, (if G.degree p = 5 then 6 else 0 : ℤ)) =
      6 * ((atFives G h).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, atFives]
  have pay := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  rw [six_total quiet dh, ← count, Relief.around rim, Relief.around rim]
  have rotate := Equiv.sum_comp (Equiv.subRight (1 : Fin 6)) (fun i => (pass R (r i) h : ℤ))
  simp only [Equiv.subRight_apply] at rotate
  rw [Finset.sum_add_distrib, rotate] at pay
  rw [Finset.sum_add_distrib]
  exact pay

omit [Fintype W] in
include geo in
theorem empty (dp : G.degree p = 5) : load R p = 0 := by
  have off (h) : ¬ Relief.Passage R h p := fun s => (Relief.surround geo s).2.1 dp
  have none (h) : ¬ Relief.Passage R p h := by intro s; have := s.1; omega
  simp [load, cost, dp, fee, Relief.invoiceAt, post, pass, off, none]

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
