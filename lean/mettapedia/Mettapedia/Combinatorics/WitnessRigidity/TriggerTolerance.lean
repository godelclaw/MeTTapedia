import Mettapedia.Combinatorics.WitnessRigidity.TriggerObservation

/-!
# Exponential ambiguity with exponential state cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {v r s b t : ℕ}

theorem Wide.count (hw : Wide v r s b) (ht : 2^(2*b)*t < 2^arity v s) :
    Requires v (r+s) b (fun U => U.card ≤ t) := by
  obtain ⟨c⟩ := split_exists v r s
  apply hw c _ (fun _ _ h hu => (card_le_card h).trans hu)
  intro y
  apply count_capacity
  rw [blocks_size,Fintype.card_fin]
  exact ht

theorem Wide.per_block (hw : Wide v r s b) (ht : 2^(2*b)*t < 2^arity v s)
    (c : Split v r s) : Requires v (r+s) b (LocalCap (blocks c) t) := by
  apply hw c _ (local_anti _ _)
  apply local_capacity
  intro y
  rw [blocks_size,Fintype.card_fin]
  exact ht

theorem Wide.observed {O : Type} (hw : Wide v r s b) (c : Split v r s)
    (p : Word (Labels v) (r+s) → O)
    (ht : ∀ y, 2^(2*b)*t < ((blocks c y).image p).card) :
    Requires v (r+s) b (SmallImage p t) :=
  hw c _ (small_image p t) fun y => image_capacity (ht y)

theorem tolerance {C : ℕ} (hv : 0 < v) (r t : ℕ) :
    2^(2*(v/C))*2^(t*arity v (r+1)) < (2:ℕ)^arity v (t*(r+1)+1) := by
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have he : arity v (t*(r+1)+1) = t*arity v (r+1) + 100*v := by unfold arity; ring
  have := Nat.div_le_self v C
  omega

/-- Set N₀ = 100v(r+1). The total number of assignment bits is (t+1)N₀.
An output can leave as many as 2^(t N₀) satisfying assignments in each
block, with the same lower bound for all t. -/
theorem exponential :
    ∃ C r : ℕ, 0 < C ∧ 0 < r ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : ℕ,
      let v := m+m
      let s := t*(r+1)+1
      let n := arity v (r+1)
      let k := 2^(t*n)
      let b := v/C
      arity v (r+s) = (t+1)*n ∧
        Nonempty (Names v (r+s)) ∧
        physical v (r+s) ≤ 8*((t+1)*n)*(height ((t+1)*n)+2) ∧
        Requires v (r+s) b (fun U => U.card ≤ k) ∧
        ∀ c : Split v r s, Requires v (r+s) b (LocalCap (blocks c) k) := by
  obtain ⟨C,r,hC,hr,m₀,h₀⟩ := broad
  refine ⟨C,r,hC,hr,m₀,fun m hm t => ?_⟩
  obtain ⟨hv,hw⟩ := h₀ m hm
  let s := t*(r+1)+1
  have he : arity (m+m) (r+s) = (t+1)*arity (m+m) (r+1) := by unfold arity s; ring
  obtain ⟨_,hn,hb,_⟩ := dimensions hv (show 0 < r+s by omega)
  rw [he] at hb
  have ht := tolerance (C := C) hv r t
  exact ⟨he,hn,hb,(hw _).count ht,(hw _).per_block ht⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
