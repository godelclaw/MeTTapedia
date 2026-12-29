import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsPaint
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutCopies

/-!
# An additive lower bound on copied variables and available witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {R : Bits I → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {r n : ℕ}

variable {G : I → I → Prop} {d : Bits Y} {yes : K → Prop} {k : K}
variable {s : ℕ} {side : I → Bool} {paint : I × I → SkipHosts.Dye}
variable [Fintype I] [Nonempty I]

omit [Fintype I] [Nonempty I] in
theorem physical {Z : Type*} (e : Tag Y ↪ Bits Z) (h : a.size ≤ n) :
    Tracks (fun x => sat e n ((a.map (value x)).code e n)) a ∅ := by
  intro x z _ y hy
  dsimp only
  rw [sat_code (a := a.map (value x)) (by simpa using h),
    sat_code (a := a.map (value z)) (by simpa using h),eval_map,eval_map]
  change evalAt a x y = true ↔ evalAt a z y = true
  rw [hy]

theorem formula_bound (hg : Host G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hN : Narrow r a ∅)
    (hd : Decodes (fun x => Success (R x) F) yes (Legal G))
    (ha : ∀ x, R x d) (hu : ∀ x, Legal G x → Alone (R x) d)
    (hk : d ∈ F k) :
    6*s < r + ((F k).card-1) := by
  have he := (ht.whole hN).budget (w := 1) hg hs (anchor_determines hd ha hu hk)
  rw [card_erase_of_mem hk,Fintype.card_fin] at he
  omega

theorem formula_many [Fintype K] (hg : Host G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hN : Narrow r a ∅)
    (hd : Decodes (fun x => Success (R x) F) yes (Legal G))
    (hv : ∀ x, Legal G x → ∃ k, Success (R x) F k)
    (hb : ∑ k, 2^(F k).card ≤ 2^n) :
    6*s < r + n := by
  have he := (ht.whole hN).cover (w := 1) hg hs (successful_cover hd hv) hb
  rw [Fintype.card_fin] at he
  omega

theorem physical_bound {Z : Type*} {e : Tag Y ↪ Bits Z}
    (hg : Host G side paint s) (hs : 0 < s)
    (ha : a.size ≤ n) (hN : a.uses.Nodup)
    (hd : Decodes (fun x => Success (sat e n ((a.map (value x)).code e n)) F) yes (Legal G))
    (hc : ∀ x, sat e n ((a.map (value x)).code e n) d)
    (hu : ∀ x, Legal G x → Alone (sat e n ((a.map (value x)).code e n)) d)
    (hk : d ∈ F k) :
    6*s+2 ≤ (F k).card := by
  have := formula_bound hg hs (physical e ha) (linear_narrow hN) hd hc hu hk
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
