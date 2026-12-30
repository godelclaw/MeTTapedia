import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockAmbiguity
import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockBudget

/-!
# Arbitrary filter quotas on the underlying assignments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {K L V : Type*} [Fintype L] [Fintype K]

def Works (G : I → I → Prop) (F : K → Labels G L → Prop)
    (a : K → ℕ) (d : Labels G L) (x : Bits I) (j : K) :=
  let H := cells (restriction G L x) (F j) (restriction G L x d)
  H.Nonempty ∧ H.card ≤ a j

omit [Fintype K] in
theorem legal_member {F : K → Labels G L → Prop} {a : K → ℕ}
    {d : Labels G L} {x : Bits I} {j : K} (h : Works G F a d x j) (hx : Legal G x) :
    F j d := by
  obtain ⟨y,hy⟩ := h.1
  obtain ⟨hf,he⟩ := mem_cells.mp hy
  exact legal_injective L hx he ▸ hf

theorem quota (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (h : Dense G side) (hb : Fintype.card L = 2)
    (F : K → Labels G L → Prop) (a : K → ℕ) (hk : ∑ j, a j ≤ 2^(Fintype.card I / 8)) :
    ∃ d, Separates (Works G F a d) (fun j => F j d) (Legal G) (Allowed G) := by
  obtain ⟨d,h'⟩ := avoid_small (restriction G L) F a (Allowed G) (budget hs hd ha h hb hk)
  exact ⟨d,fun x j hj => ⟨legal_member hj,fun hd =>
    by_contra fun hx => (h' x hx j hd).not_ge hj.2⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
