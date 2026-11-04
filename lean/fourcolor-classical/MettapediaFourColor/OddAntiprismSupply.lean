import MettapediaFourColor.OddAntiprismSites

/-!
# Geometric joint supply for odd capped antiprisms

The partition's centres are independent. Every surviving vertex has odd
degree and receives exactly one parity flip. Both odd poles are included,
so the joint native filling gives an Eulerian sphere for every odd rim
length at least five, including the icosahedron.
-/

namespace FourColor.OddAntiprism

open Equiv Equiv.Perm AntiprismDarts FanHoleSite FanHoleBatch EulerianSphere
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem independent (k : ℕ) : Independent (system k) (sites k) := by
  intro i j different
  constructor
  · rw [site_hub,site_hub]
    exact fun same => different (congrArg Prod.fst (footprint_injective k same))
  · rw [site_hub,site_hub]
    change ¬ (rotationPrimalGraph (AntiprismDarts.system (cycle k) 0
      (FiniteAntiprism.no_fixed (2*k)))).Adj _ _
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j
      all_goals try exact False.elim (different rfl)
      all_goals simp only [footprint]
      all_goals first | rw [top_adj] | rw [bottom_adj] | rw [cross_adj] |
        rw [SimpleGraph.adj_comm,cross_adj]
      all_goals simp only [Fin.ext_iff,cycle_last,cycle_small_value]
      all_goals simp only [small,last,Fin.val_mk]
      all_goals omega
    · have bound := j.isLt
      fin_cases i
      all_goals simp only [footprint]
      all_goals first | rw [top_adj] | rw [bottom_adj] | rw [cross_adj] |
        rw [SimpleGraph.adj_comm,cross_adj]
      all_goals simp only [Fin.ext_iff,cycle_last,cycle_small_value,cycle_ordinary_value]
      all_goals simp only [small,last,ordinary,Fin.val_mk]
      all_goals omega
    · have bound := i.isLt
      fin_cases j
      all_goals simp only [footprint]
      all_goals first | rw [top_adj] | rw [bottom_adj] | rw [cross_adj] |
        rw [SimpleGraph.adj_comm,cross_adj]
      all_goals simp only [Fin.ext_iff,cycle_last,cycle_small_value,cycle_ordinary_value]
      all_goals simp only [small,last,ordinary,Fin.val_mk]
      all_goals omega
    · simp only [footprint]
      rw [top_adj]
      simp only [Fin.ext_iff,cycle_ordinary_value]
      simp only [ordinary,Fin.val_mk]
      omega

theorem retained_contribution (k : ℕ) (v : Vertex (Column k)) (kept : v ∈ Kept (sites k)) :
    (∑ i : Selection k, (sites k i).contribution v) = 1 := by
  have partition := joint_vertex_partition k v
  have zero (i : Selection k) : (if (sites k i).hub = v then (1 : ℕ) else 0) = 0 := by
    exact if_neg (kept i).symm
  simpa only [zero,Nat.zero_add] using partition

theorem all_degrees_odd (k : ℕ) (v : Vertex (Column k)) : degree (system k) v % 2 = 1 := by
  unfold system FiniteAntiprism.system
  rcases v with ⟨side,i⟩ | pole
  · cases side
    · rw [degree_top]
    · rw [degree_bottom]
  · cases pole
    · rw [degree_north]
      simp [Column]
    · rw [degree_south]
      simp [Column]

theorem cancel (k : ℕ) : Cancel (sites k) := by
  intro v kept
  rw [retained_contribution k v kept]
  have odd := all_degrees_odd k v
  omega

theorem supplied_output (k : ℕ) : Nonempty (Output (system k) (sites k)) :=
  output_exists _ _ (FiniteAntiprism.native_geometry (2*k)) (independent k) (cancel k)

theorem four_colourable (k : ℕ) : (FiniteAntiprism.graph (2*k)).Colorable 4 :=
  FanHoleBatch.four_colourable _ (FiniteAntiprism.native_geometry (2*k)) _ (independent k) (cancel k)

theorem supplied_exact_reduction (k : ℕ) :
    ∃ out : Output (system k) (sites k),
      Fintype.card out.rotation.D = 18*k+42 ∧
      Fintype.card out.rotation.D + 6*(k+3) = Fintype.card (system k).D := by
  obtain ⟨out⟩ := supplied_output k
  have reduction := out.darts
  have selected : Fintype.card (Selection k) = k+3 := by simp [Selection,Nat.add_comm]
  rw [selected] at reduction
  have original : Fintype.card (system k).D = 12*(2*k+5) := by
    change Fintype.card (Fin 12 × Fin (2*k+5)) = _
    simp
  exact ⟨out,by omega,reduction⟩

end
end FourColor.OddAntiprism
