import Mettapedia.Combinatorics.WitnessRigidity.IsolationEdges

/-!
# A partition of the witness space that defeats every incidence table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection LabelCover
open scoped Classical

noncomputable section

variable {I Y K L : Type*} {G : I → I → Prop} {side : I → Bool}
variable {F : K → Finset Y} {T : I → Finset L} {d : Y}

theorem edge_unique (ha : Across G side) {i j : I} (hi : G i j)
    {e f : I × I} (he : G e.1 e.2) (hf : G f.1 f.2) (hs : side e.1 = side f.1)
    (h₁ : endpoints e i = true) (h₂ : endpoints e j = true)
    (h₃ : endpoints f i = true) (h₄ : endpoints f j = true) : e = f := by
  have hn := ha _ _ hi
  have hu := ha _ _ he
  have hv := ha _ _ hf
  rw [endpoints_true] at h₁ h₂ h₃ h₄
  apply Prod.ext <;> grind

variable [Fintype I]

def Extracts (T : I → Finset L) (g : Y → L) (d : Y)
    (G : I → I → Prop) (F : K → Finset Y) :=
  ∃ yes, Decodes (fun x => Success (extend d g (Enabled T x)) F) yes (Legal G)

theorem edge_count (ht : Represents T (Legal G)) (ha : Across G side) {g : Y → L}
    (hr : Extracts T g d G F) {k : K} (hk : d ∈ F k) :
    (arcs G).card ≤ 2*((F k).card-1) := by
  have hp : ∃ x, Legal G x := ⟨fun _ => false,by simp [Legal]⟩
  let x := fun e : ↥(arcs G) => endpoints e.val
  let tag := fun e : ↥(arcs G) => side e.val.1
  have he (e : ↥(arcs G)) : G e.val.1 e.val.2 := (mem_filter.mp e.property).2
  have hu := mandatory (R := fun z => extend d g (Enabled T z)) (F := F)
    hp (fun _ => Or.inl rfl) (fun z hz => extend_alone d g ((ht z).mp hz))
    x tag (fun e => endpoints_illegal (he e))
  rw [← Fintype.card_coe,← Fintype.card_bool]
  refine hu ?_ hr hk
  intro e f y hs hn h₁ h₂
  have hh := Or.resolve_left h₁ hn
  have hv := Or.resolve_left h₂ hn
  obtain ⟨i,j,hg,hi,hj⟩ := active_pair ht hh
  exact Subtype.ext (edge_unique ha hg (he e) (he f) hs (hh.2 _ hi) (hh.2 _ hj)
    (hv.2 _ hi) (hv.2 _ hj))

def PartitionCover (F : K → Finset Y) (m : ℕ) :=
  (∀ d, ∃ k, d ∈ F k) ∧ ∀ k, (F k).card ≤ m

theorem PartitionCover.blocks {m : ℕ} (h : PartitionCover F m) (ha : Across G side)
    (he : 2*m ≤ (arcs G).card) (ht : Represents T (Legal G)) (g : Y → L) (d : Y) :
    ¬ Extracts T g d G F := by
  intro hr
  obtain ⟨k,hk⟩ := h.1 d
  have hc := edge_count ht ha hr hk
  have hb := h.2 k
  have hu := card_pos.mpr (show (F k).Nonempty from ⟨_,hk⟩)
  omega

theorem PartitionCover.rich {m : ℕ} (h : PartitionCover F m) (ha : Across G side)
    (he : m ≤ 49 * Fintype.card I) (hg : Rich G) (ht : Represents T (Legal G))
    (g : Y → L) (d : Y) : ¬ Extracts T g d G F := by
  exact h.blocks ha (by unfold Rich at hg;omega) ht g d

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
