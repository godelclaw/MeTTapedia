import Mettapedia.Combinatorics.WitnessRigidity.ReplicationHosts
import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerSize

/-!
# Paying only for repeated sites and the boundary of the reserve
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve SkipProgram SkipSparse SkipLoad Replication
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

variable {b h r k l : ℕ} {Q : Type} {M : Machine I Q}

omit [Fintype I] in
theorem private_of [Nontrivial B] (hi : Private (pad d T) a x i) : Private d a x i := by
  obtain ⟨c,hc⟩ := exists_ne a
  exact ⟨(mem_union.mp hi.1).resolve_right (fun h => hc (hi.2 c (mem_union_right _ h))),
    fun k hk => hi.2 k (mem_union_left _ hk)⟩

theorem repeated_pad [Fintype B] (d : B → Block I) (T : Finset I) (x : Bits I) :
    repeated (pad d T) x ⊆ repeated d x ∪ T := by
  intro i hi
  obtain ⟨a,c,hn,ha,hc⟩ := repeated_iff.mp hi
  by_cases he : i ∈ T
  · exact mem_union_right _ he
  exact mem_union_left _ (repeated_iff.mpr ⟨a,c,hn,(mem_union.mp ha).resolve_right he,
    (mem_union.mp hc).resolve_right he⟩)

/-- The cell restriction is needed only for the soundness of a completed window. -/
theorem valid (hb : 0 < b) (σ : Fin (b+1) → Q)
    (hs : ∀ x, cell v s x → ResidualMemory.Wins M x → Legal G x) :
    ∀ x, cell v s x → Pass (window M σ) x → Legal G x := by
  intro x hx hp
  obtain ⟨t,ht⟩ := reaches hp hb (Fin.last b)
  exact hs x hx ⟨t,by change accept M (run M x M.start t); rw [ht]; exact (hp ⟨0,hb⟩).2.1⟩

theorem fit [Nontrivial (Fin b)] (hd : ∀ i, (nb G i).card ≤ 100)
    (hw : Within M x r) (hk : Fintype.card I < b*k)
    (hx : cell v s x) (hv : Short v h)
    (hr : 7500400*(r+101*h) ≤ 79200 * Fintype.card I) :
    ∃ (σ : Fin (b+1) → Q) (S : Finset I), S.card ≤ h ∧ Selected (window M σ) v s S x ∧
      PercentRead.Fits G (pad (window M σ) (boundary G S)) x k := by
  obtain ⟨t,ht,hu⟩ := hw.first
  have hg := clock_cuts M x t hk
  let d := Replication.pieces M x b (clock M x t k)
  obtain ⟨S,hS,he⟩ := reserve hv d hx
  refine ⟨marks M x b (clock M x t k),S,hS,he,ht.pass hg,?_,?_⟩
  · exact fun a => ht.small hk a _ (fun _ hi => private_of (in_pool.mp hi).1)
  have hc := (card_le_card (ht.repeated_sub hg)).trans hu
  have hp := (card_le_card (repeated_pad d (boundary G S) x)).trans (card_union_le _ _)
  have hb := boundary_size hd S
  change (repeated d x).card ≤ r at hc
  exact (charge_le G (pad d (boundary G S)) x).trans
    ((Nat.mul_le_mul_left 7500400 (show (repeated (pad d (boundary G S)) x).card ≤ r+101*h
      by omega)).trans hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
