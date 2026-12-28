import Mettapedia.Combinatorics.WitnessRigidity.TripleEdges

/-!
# A state lower bound on three-literal clauses with visible auxiliary bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw RereadGap SkipProgram
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {r m D : ℕ}
variable {K V : Type*} [Fintype K]
variable {s : Slots I (EdgeBit G r) m}

abbrev Full (G : I → I → Prop) (r m : ℕ) := Var (EdgeBit G r) I m
abbrev Rows (I : Type) (m : ℕ) := Clauses I m ⊕ I

def view {Y J : Type*} (π : Bits Y → V) (A : Grid Y J) (v : V) :=
  ∃ z, models A z ∧ π z = v

theorem view_id {Y J : Type*} (A : Grid Y J) : view id A = models A := by
  ext z
  simp [view]

theorem view_fiber (h : Observes s (localBits G r))
    (π : Bits (Full G r m) → V) (x : Bits I) (d : Labels G (Word r)) :
    view π (instanceGrid s (flat d) x) =
      fiber (restriction G (Word r)) (π ∘ encode s ∘ flat) d x := by
  ext v
  simp only [view,grid_models h,fiber,Function.comp_apply]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

/-- All headers, pattern tests and signs except the designated sign in
each vertex row are fixed. Even the choice of variable names may follow
the choice of the designated point. -/
def Forces (D : ℕ) (s : Slots I (EdgeBit G r) m)
    (π : Bits (Full G r m) → V) (F : K → Finset V) :=
  ∃ d : Labels G (Word r),
    (∀ x, models (instanceGrid s (flat d) x) (encode s (flat d))) ∧
    ∀ (R : Type) [Fintype R] (e : Full G r m ↪ Bits R),
    ∀ (Q : Type) [Fintype Q] (M : Machine (Address (Rows I m) R) Q) (out : Q → K),
    (∀ x, Selects M out (pack e (instanceGrid s (flat d) x))
      (Isolation.Success (view π (instanceGrid s (flat d) x)) F)
      (Fintype.card I / 10000)) →
    2^(Fintype.card I / D) ≤ Fintype.card Q

omit [Fintype K] in
theorem from_decoder (h : GapHard D G) (ho : Observes s (localBits G r))
    (π : Bits (Full G r m) → V) (F : K → Finset V)
    (d : Labels G (Word r))
    (hd : Separates (fun x => Isolation.Success
      (fiber (restriction G (Word r)) (π ∘ encode s ∘ flat) d x) F)
      (fun j => π (encode s (flat d)) ∈ F j) (Legal G)
      (near G (Fintype.card I / gapDenominator D))) :
    Forces D s π F := by
  refine ⟨d,fun x => ?_,?_⟩
  · rw [grid_models ho]
    exact ⟨d,rfl,rfl⟩
  · intro R _ e Q _ M out hs
    let p := wiring e (tests s) none (chosen s (flat d))
    apply hard_select (p := p) (M := M) (out := out) h hd _ (separate _ _ _ _ _)
    intro x
    rw [← view_fiber ho]
    unfold p
    rw [realize]
    exact hs x

theorem force_view (h : GapHard D G) (ho : Observes s (localBits G r))
    (π : Bits (Full G r m) → V) (hp : Function.Injective (π ∘ encode s))
    (F : K → Finset V)
    (hk : 2^Fintype.card I * Fintype.card K <
      Fintype.card (Word r) ^ (Fintype.card I / gapDenominator D + 1)) :
    Forces D s π F := by
  obtain ⟨d,hd⟩ := lock_decode G _ _ (hp.comp flat_injective) F hk
  exact from_decoder h ho π F d hd

theorem both_views {s : Slots I (EdgeBit G (width D)) m} (h : GapHard D G) (ho : Observes s (localBits G (width D)))
    (hk : Fintype.card K ≤ 2^Fintype.card I) :
    (∀ F : K → Finset (Bits (Full G (width D) m)), Forces D s id F) ∧
    (∀ F : K → Finset (Bits (EdgeBit G (width D))), Forces D s raw F) := by
  constructor
  · exact fun F => force_view h ho id (encode_injective s) F (enough _ _ _ hk)
  · exact fun F => force_view h ho raw (fun _ _ he => he) F (enough _ _ _ hk)

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
