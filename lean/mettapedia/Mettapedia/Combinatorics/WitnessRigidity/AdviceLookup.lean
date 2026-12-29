import Mettapedia.Combinatorics.WitnessRigidity.AdviceReserve

/-!
# Testing a partitioned label in an ordinary prefix formula
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula
open scoped Classical

noncomputable section

variable {I : Type} {Y L Ω R : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {G : I → I → Prop} {μ : Bits I → ℝ} {D b k t : ℕ}

/-- A common test size is enough. All tests may read the entire witness.
Only varying input bits have to occur at separate physical addresses. -/
theorem tests_realize (e : Tag Y ↪ Bits R) (T : I → Finset L)
    (g : Ω → Bits Y → L) {r : ℕ}
    (ht : ∀ w i, Test r (fun y => g w y ∈ T i))
    (hb : budget (Fintype.card I) (Fintype.card Y) r ≤ b) :
    Realizes g T (dom e b) (sat e b) := by
  intro w d
  obtain ⟨a,ha,hu,ea⟩ := build d (fun i y => g w y ∈ T i) (ht w)
  have hn : a.uses.Nodup := by rw [hu]; exact nodup_toList _
  obtain ⟨p,hp,he⟩ := Form.wire e (ha.trans hb) hn
  refine ⟨p,hp,fun x => ⟨(he x).1,?_⟩⟩
  funext y
  exact propext (((he x).2 y).trans (ea x y))

def rowSize (t k : ℕ) :=
  label_size (indexBits t) k + (1 + 100 * (label_size t k + 1)) + 1

def lookupSize (t k : ℕ) := 1 + Fintype.card (Index t) * (rowSize t k + 1)

def lookupCapacity (v n t k : ℕ) := budget v n (lookupSize t k)

theorem row_test (hk : Fintype.card Y ≤ 2^k) (w : Table Y t)
    {S : Finset (Letter t)} (hs : S.card ≤ 100) (i : Index t) :
    Test (rowSize t k) (fun y => label w.1 y = i ∧ label (w.2 i) y ∈ S) := by
  obtain ⟨a,ha,ea⟩ := label_test hk w.1 i
  obtain ⟨f,hf,ef⟩ := membership hk (w.2 i) hs
  rw [Fintype.card_fin] at ha hf
  refine ⟨Form.meet a f,?_,?_⟩
  · rw [rowSize,Form.size]
    omega
  · simp [Form.eval,ea,ef]

theorem lookup_test (hk : Fintype.card Y ≤ 2^k) (w : Table Y t)
    {S : Finset (Letter t)} (hs : S.card ≤ 100) :
    Test (lookupSize t k) (fun y => lookup w y ∈ S) := by
  obtain ⟨a,ha,ea⟩ := any_test (P := fun i y =>
    label w.1 y = i ∧ label (w.2 i) y ∈ S) univ (fun i _ => row_test hk w hs i)
  rw [card_univ] at ha
  exact ⟨a,ha,by simpa [lookup] using ea⟩

theorem lookup_realizes (e : Tag Y ↪ Bits R)
    {T : I → Finset (Letter t)} (ht : ∀ i, (T i).card ≤ 100)
    (hk : Fintype.card Y ≤ 2^k)
    (hb : lookupCapacity (Fintype.card I) (Fintype.card Y) t k ≤ b) :
    Realizes lookup T (dom e b) (sat e b) :=
  tests_realize e T _ (fun w i => lookup_test hk w (ht i)) hb

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
