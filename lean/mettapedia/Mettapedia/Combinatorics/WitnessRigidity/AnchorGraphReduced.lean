import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphGrid
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFold

/-!
# A nonlinear upper bound on the number of filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

def budget (k : ℕ) := (32^k / 5^k + 1) * (5*k+1)

theorem reduce (A : Type*) [Fintype A] :
    ∃ f : (A → Plane) → Fin (budget (Fintype.card A)), Proper (Power A Related) f := by
  let k := Fintype.card A
  have hn : Fintype.card Short = 32 := by simp [Short,Bits]
  have hb : Fintype.card Short ^ k ≤ (32^k / 5^k + 1) * 5^k := by
    rw [hn,Nat.add_mul,one_mul]
    exact (Nat.lt_div_mul_add (show 0 < 5^k by positivity)).le
  have hr : Fintype.card Short ^ k < 2 ^ (5*k+1) := by
    rw [hn,pow_succ,pow_mul]
    change 32^k < 32^k * 2
    exact lt_mul_of_one_lt_right (by positivity) (by decide)
  obtain ⟨f,hf⟩ := five.repeated A hb hr
  exact ⟨_,respects.lift (fun _ => .inl rfl) hf⟩

theorem smaller {J A V : Type*} [Fintype J] [Fintype A] {n : ℕ}
    {s : Slots (J × Site) (J × Site) n} {e : (J × Site → Bits A) → V}
    (hs : Listing s (copies J edge)) (he : Function.Injective e) :
    ∃ F : Fin (budget (Fintype.card J * Fintype.card A)) → Finset V,
      Anchors (Conflict s) e F := by
  apply (colors_iff (center _ _) he).mpr
  rw [copies_eq hs,← Fintype.card_prod]
  obtain ⟨_,hf⟩ := reduce (J × A)
  exact ⟨_,hf.transfer _⟩

theorem reduced_grid {J V : Type} [Fintype J] {n : ℕ}
    {s : Slots (Places J) (Places J) n} {π : Observe J n V}
    (hs : Listing s (copies J edge)) (he : Function.Injective (π ∘ wire s)) :
    ∃ F : Fin (budget (Fintype.card J * 8)) → Finset V, Common s π F := by
  simp_rw [common_iff hs]
  rw [← show Fintype.card Addr = 8 by simp [Addr]]
  exact smaller hs he

theorem gain : 7 * budget 32 < 8^32 := by decide +kernel

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
