import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankBlank

/-!
# Signed witness fibers as a shared pool of Boolean terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

theorem Signed.mute (hs : Signed R) (H : Finset I) :
    Signed (fun x => R (SelectiveBank.mute H x)) := by
  rintro y ⟨x,hx⟩
  obtain ⟨S,t,h⟩ := hs y ⟨_,hx⟩
  refine ⟨S \ H,t,fun z => ?_⟩
  dsimp only
  rw [h]
  constructor
  · intro he i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    simpa [SelectiveBank.mute,hj] using he i hi
  intro he i hi
  by_cases hj : i ∈ H
  · simpa [SelectiveBank.mute,hj] using (h _).mp hx i hi
  simpa [SelectiveBank.mute,hj] using he i (mem_sdiff.mpr ⟨hi,hj⟩)

theorem Signed.compile (hs : Signed R) :
    ∃ T : W → Pins I, ∀ y, (∃ x, R x y) → ∀ x, Fits (T y) x ↔ R x y := by
  have he (y : W) : ∃ t : Pins I, (∃ x, R x y) → ∀ x, Fits t x ↔ R x y := by
    by_cases h : ∃ x, R x y
    · obtain ⟨S,t,hh⟩ := hs y h
      refine ⟨fun i => if i ∈ S then some (t i) else none,fun _ x => ?_⟩
      rw [hh]
      constructor
      · exact fun hf i hi => hf i _ (ite_eq_left hi)
      intro hf i b hi
      dsimp only at hi
      split at hi
      · exact (hf i ‹_›).trans (Option.some.inj hi)
      contradiction
    exact ⟨fun _ => none,fun ha => (h ha).elim⟩
  choose T ht using he
  exact ⟨T,ht⟩

def row (R : Bits I → W → Prop) (F : K → Finset W) (d : W) (k : K) :=
  (F k).filter (fun y => y ≠ d ∧ ∃ x, R x y)

theorem row_iff {k : K} {T : W → Pins I}
    (ht : ∀ y, (∃ x, R x y) → ∀ x, Fits (T y) x ↔ R x y)
    (hd : R x d) (hk : d ∈ F k) :
    DNF T (row R F d k) x ↔ ¬Success (R x) F k := by
  rw [shared_success hd hk,not_not]
  constructor
  · rintro ⟨y,hy,hx⟩
    obtain ⟨hy,hne,he⟩ := mem_filter.mp hy
    exact ⟨y,hy,hne,(ht y he x).mp hx⟩
  rintro ⟨y,hy,hne,hx⟩
  have he : ∃ x, R x y := ⟨x,hx⟩
  exact ⟨y,mem_filter.mpr ⟨hy,hne,he⟩,(ht y he x).mpr hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
