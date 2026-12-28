import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostCharge

/-!
# Restoring a certified result after overriding a shared negation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}
variable {V W D' U' : Pool (X × Bool)} {w : X × Bool → Bool}

theorem agrees (h : w ∘ honest p = f) {y : Y} (hp : p (e y) = false) :
    w (force e y) = f (e y) := by
  rw [← h]
  simp [force,honest,hp]

theorem corrected (h : w ∘ honest p = f) (hp : p ∘ e ≤ f ∘ e) :
    binary false (p ∘ e) (w ∘ force e) = f ∘ e := by
  funext y
  cases hq : p (e y) with
  | false => simp [binary,hq,agrees h hq]
  | true => simp [binary,hq,show f (e y) = true from Bool.le_iff_imp.mp (hp y) hq]

theorem forced_varies (h : w ∘ honest p = f) (hp : p ∘ e ≤ f ∘ e)
    (hn : p ∘ e ≠ f ∘ e) (hv : Varies (f ∘ e)) : Varies (w ∘ force e) := by
  by_contra hc
  have he := corrected h hp
  have hh := constant_iff.mp hc
  simp only [constants,mem_insert,mem_singleton] at hh
  rcases hh with hh|hh
  · apply hn
    rw [hh] at he
    rw [← he]
    funext y
    simp [binary]
  · rw [hh] at he
    obtain ⟨x,y,hxy⟩ := hv
    apply hxy
    rw [← he]
    simp [binary]

theorem finish {P Q : Pool Y} (h : w ∘ honest p = f) (hp : p ∘ e ≤ f ∘ e)
    (hb : Builds (start P) Q i j)
    (hu : p ∘ e ∈ Q) (hw : w ∘ force e ∈ Q) :
    Cost P (f ∘ e) i (j + repair e w f) := by
  unfold repair
  split
  next he => exact ⟨Q,hb,he ▸ hw⟩
  next =>
    have hg : Builds Q (insert (binary false (p ∘ e) (w ∘ force e)) Q) 0 1 :=
      .bin false hu hw (.stop _)
    refine ⟨_,hb.chain hg,?_⟩
    exact mem_insert.mpr (.inl (corrected h hp).symm)

theorem restore {P : Pool Y} (hb : Builds (exposed (start S)) W k n)
    (hu : p ∘ Prod.fst ∈ W) (hw : w ∈ W)
    (hf : w ∘ honest p = f) (hp : p ∘ e ≤ f ∘ e)
    (hn : p ∘ e ≠ f ∘ e) (hv : Varies (f ∘ e)) (hv' : Varies (p ∘ e))
    (hs : Essential S f m) (hi : pull e (start S) ⊆ start P) :
    ∃ a b, a ≤ k ∧ Cost P (f ∘ e) a b ∧ b + m ≤ n + (live e (start S)).card := by
  obtain ⟨a,b,ha,_,hb',ht⟩ := hb.transfer (force e)
  obtain ⟨Q,hq,hsub⟩ := hb'.enlarge ((force_pull _ _).trans hi)
  have hc := charge ht hv' (forced_varies hf hp hn hv) hv hs hf
    (union_subset (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hw))
  exact ⟨a,_,ha,finish hf hp hq (hsub (pull_wire _ hu)) (hsub (pull_wire _ hw)),hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
