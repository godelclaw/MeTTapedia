import Mettapedia.Combinatorics.WitnessRigidity.PrivateSharp
import Mettapedia.Combinatorics.WitnessRigidity.TripleShort

/-!
# Quasilinear grids with the paired alphabet
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw SkipTrace RereadGap PrivateFaces
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {r m D : ℕ}

variable {K V : Type} [Fintype K] {d : ℕ} {side : I → Bool}

theorem paired_forces {s : Slots I (EdgeBit G r) m}
    (h : GapHard D G) (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (hr : 800*gapDenominator D ≤ Fintype.card (Word r) ^ 2)
    (ho : Observes s (localBits G r))
    (π : Bits (Full G r m) → V) (hp : Function.Injective (π ∘ encode s))
    (F : K → Finset V) (hk : Fintype.card K ≤ 2^(Fintype.card I / gapDenominator D / 2)) :
    Forces D s π F := by
  let b : Labels G (Word r) := fun _ _ => false
  have he : 0 < gapDenominator D := by unfold gapDenominator; omega
  have hc := count_direction b hs ha (arc_bound hd) he hr hk
  obtain ⟨z,_,hz⟩ := graph_selector h b (hp.comp flat_injective) F hc
  refine ⟨z,fun x => ?_,?_⟩
  · rw [grid_models ho]
    exact ⟨z,rfl,rfl⟩
  · intro R _ e Q _ M out ht
    apply hz _ (wiring e (tests s) none (chosen s (flat z))) (separate _ _ _ _ _) Q M out
    intro x
    rw [realize]
    have hx := ht x
    rw [view_fiber ho] at hx
    exact hx

theorem paired_grids (h : GapHard D G) (hs : ∀ i j, G i j → G j i)
    (ha : Across G side) (hd : ∀ i, (nb G i).card ≤ 100)
    (hi : 64 + scale (pairWidth (gapDenominator D)) +
      onset (gapDenominator D*2) (4*d) ≤ Fintype.card I) :
    let r := pairWidth (gapDenominator D)
    let l := 200*r
    let Y := Full G r l
    let J := Rows I l
    let n := Fintype.card I
    let c := scale r
    size Y J ≤ c*n*3*(Nat.clog 2 c + Nat.clog 2 n + 1) ∧
    GridBound D n d (models (Y := Y) (J := J)) ∧
    GridBound D n d (view (raw (V := EdgeBit G r) (I := I) (m := l)) (J := J)) := by
  let r := pairWidth (gapDenominator D)
  obtain ⟨s,ho⟩ := observe _ (local_bound hs hd r)
  have hc := arc_bound hd
  obtain ⟨hv,hj⟩ := count_bounds hc (by omega) r
  obtain ⟨hf,hr⟩ := both_menus (by omega) hc r
  have he : 0 < gapDenominator D*2 := by unfold gapDenominator; omega
  have hk := poly_size (d := d) hv hj (by unfold r; omega) he (by omega)
  rw [← Nat.div_div_eq_div_mul] at hk
  refine ⟨bit_bound hv hj,⟨hf,?_⟩,⟨hr,?_⟩⟩
  · intro K Q _ _ hK e F M out ht
    obtain ⟨z,hz,hl⟩ := paired_forces h hs ha hd (pair_bits _) ho id
      (encode_injective s) F (hK.trans hk)
    apply hl _ e Q M out
    intro x
    rw [view_id]
    exact ht _ ⟨_,hz x⟩
  · intro K Q _ _ hK e F M out ht
    obtain ⟨z,hz,hl⟩ := paired_forces h hs ha hd (pair_bits _) ho raw
      (fun _ _ h' => h') F (hK.trans hk)
    exact hl _ e Q M out fun x => ht _ ⟨_,hz x⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
