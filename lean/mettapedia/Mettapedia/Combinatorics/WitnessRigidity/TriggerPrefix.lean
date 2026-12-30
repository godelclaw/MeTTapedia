import Mettapedia.Combinatorics.WitnessRigidity.TriggerPhysical

/-!
# Arbitrary subsets of the assignment space as terminal outputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

/-- Every branch has its own affine promise on the physical bits.
The output may be any subset at all, fixed only by branch and state. -/
def Direct (v r b : ℕ) :=
  ∀ (A : Type) [Fintype A] (Q : A → Type) [∀ j, Fintype (Q j)],
    Fintype.card A ≤ 2^b →
    ∀ (e : Names v r)
      (M : ∀ j, Machine (Physical v r) (Q j))
      (out : ∀ j, Q j → Column (Labels v) r)
      (w : A → Physical v r → Fin b → ZMod 2) (s : A → Fin b → ZMod 2),
      Selector w s M out (dom e (symbols v r)) (sat e (symbols v r))
        (fun _ k => k) (v/95) →
      ∃ j, 2^b < Fintype.card (Q j)

theorem Lower.direct {v r b : ℕ} (h : Lower v r b) : Direct v r b := by
  intro A _ Q _ ha e M out w s hs
  exact h A _ (fun _ => Fin b → ZMod 2) Q ha e (fun _ k => k) M out w s
    (fun j => Light.bits (w j)) hs

/-- A single sequence of ordinary prefix layouts admits quadratic valid
menus, yet even the unrestricted output alphabet forces large programs. -/
theorem unrestricted :
    ∃ C r : ℕ, 0 < C ∧ 0 < r ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let v := m+m
      let n := 100*v*r
      let B := physical v r
      Nonempty (Names v r) ∧ Fintype.card (Physical v r) = B ∧
        B ≤ 8*n*(height n + 2) ∧ Fintype.card (Menu n B) ≤ B^2 ∧
        (∀ e : Names v r, ∃ F : Menu n B → Column (Labels v) r,
          (∀ j, Affine (F j)) ∧ Valid (sat e (symbols v r)) F) ∧
        Lower v r (v/C) ∧ Direct v r (v/C) := by
  obtain ⟨C,r,hC,hr,m₀,h₀⟩ := Trigger.all_large
  refine ⟨C,r,hC,hr,m₀,fun m hm => ?_⟩
  obtain ⟨hv,hl⟩ := h₀ m hm
  obtain ⟨_,he,hb,_⟩ := dimensions hv hr
  obtain ⟨hn,hf⟩ := menus hv hr
  exact ⟨he,fields _ _,hb,hn,hf,hl,hl.direct⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
