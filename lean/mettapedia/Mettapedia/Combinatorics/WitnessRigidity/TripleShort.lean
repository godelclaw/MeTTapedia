import Mettapedia.Combinatorics.WitnessRigidity.TripleList

/-!
# State lower bounds for every fixed list on the whole grid domain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw RereadGap SkipProgram
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {r m D : ℕ}

variable {K Z V : Type} [Fintype K] {d : ℕ}

theorem short_forces {s : Slots I (EdgeBit G (shortWidth D)) m}
    (h : GapHard D G) (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (ho : Observes s (localBits G (shortWidth D)))
    (π : Bits (Full G (shortWidth D) m) → V) (hp : Function.Injective (π ∘ encode s))
    (F : K → Finset V) (hk : Fintype.card K ≤ 2^(Fintype.card I / gapDenominator D)) :
    Forces D s π F := by
  obtain ⟨z,hz⟩ := short_decode G _ (hp.comp flat_injective) F ha hk
  exact from_decoder h ho π F z hz

/-- Only grids having at least one model impose obligations. The index
must isolate an observation, so two models with the same observation
count once in the projected version. -/
def GridBound (D n d : ℕ) {Y J Z : Type} [Fintype Y] [Fintype J] [Fintype Z]
    (R : Grid Y J → Bits Z → Prop) :=
  HasMenu R ∧
  ∀ (K Q : Type) [Fintype K] [Fintype Q], Fintype.card K ≤ size Y J ^ d →
    ∀ (e : Y ↪ Bits (Names Y)) (F : K → Finset (Bits Z))
      (M : Machine (Address J (Names Y)) Q) (out : Q → K),
      (∀ A, (∃ z, models A z) → Selects M out (pack e A) (Isolation.Success (R A) F)
        (n/10000)) → 2^(n/D) ≤ Fintype.card Q

theorem grid_bound [Fintype Z] {s : Slots I (EdgeBit G (shortWidth D)) m}
    (h : GapHard D G) (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (ho : Observes s (localBits G (shortWidth D)))
    (π : Bits (Full G (shortWidth D) m) → Bits Z)
    (hp : Function.Injective (π ∘ encode s))
    (hv : HasMenu (view π (J := Rows I m)))
    (hk : size (Full G (shortWidth D) m) (Rows I m) ^ d ≤
      2^(Fintype.card I / gapDenominator D)) :
    GridBound D (Fintype.card I) d (view π (J := Rows I m)) := by
  refine ⟨hv,?_⟩
  intro K Q _ _ hK e F M out hs
  obtain ⟨z,hz,hl⟩ := short_forces h ha ho π hp F (hK.trans hk)
  exact hl _ e Q M out fun x => hs _ ⟨_,hz x⟩

theorem short_grids (h : GapHard D G) (hs : ∀ i j, G i j → G j i)
    (hd : ∀ i, (nb G i).card ≤ 100)
    (hi : 64 + scale (shortWidth D) + onset (gapDenominator D) (4*d) ≤ Fintype.card I) :
    let r := shortWidth D
    let l := 200*r
    let Y := Full G r l
    let J := Rows I l
    let n := Fintype.card I
    let c := scale r
    size Y J ≤ c*n*3*(Nat.clog 2 c + Nat.clog 2 n + 1) ∧
    GridBound D n d (models (Y := Y) (J := J)) ∧
    GridBound D n d (view (raw (V := EdgeBit G r) (I := I) (m := l)) (J := J)) := by
  obtain ⟨s,ho⟩ := observe _ (local_bound hs hd (shortWidth D))
  have ha := arc_bound hd
  obtain ⟨hb,hc⟩ := count_bounds ha (by omega) (shortWidth D)
  obtain ⟨hf,hr⟩ := both_menus (by omega) ha (shortWidth D)
  have he : 0 < gapDenominator D := by unfold gapDenominator; omega
  have hk := poly_size (d := d) hb hc (by omega) he (by omega)
  refine ⟨bit_bound hb hc,?_,grid_bound h ha ho raw (fun _ _ h' => h') hr hk⟩
  have hv : view (id (α := Bits (Full G (shortWidth D) (200*shortWidth D))))
      (J := Rows I (200*shortWidth D)) = models := funext view_id
  rw [← hv] at hf ⊢
  exact grid_bound h ha ho id (encode_injective s) hf hk

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
