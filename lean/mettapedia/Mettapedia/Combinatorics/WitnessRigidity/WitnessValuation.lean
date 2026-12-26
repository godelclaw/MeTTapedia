import Mettapedia.Combinatorics.WitnessRigidity.Priced
import Mettapedia.Algebra.QuantaleWeakness

/-!
# Which aggregations of extension worlds detect the loss of a witness?

Each attainable continuation and threshold is one world. For a known
shrinking menu, equality of Bennett counts on a sufficiently rich finite
test space detects preservation. Without the inclusion, equal counts
need not identify the same worlds. A second characterization uses
all antitone valuations into any one nontrivial complete lattice.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Mettapedia.Algebra.QuantaleWeakness
open Finset
open scoped Classical
variable {W X P Q : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}
    {s d : Finset W} {U : Finset (X × P)}

noncomputable def worlds (R : W → X → Prop) (p : W → X → P)
    (U : Finset (X × P)) (s : Finset W) :=
  U.filter fun z => Within R p s z.1 z.2

theorem mem_worlds {x : X} {b : P} :
    (x,b) ∈ worlds R p U s ↔ (x,b) ∈ U ∧ Within R p s x b := mem_filter

theorem Covers.worlds_subset (h : Covers R p s d) :
    worlds R p U s ⊆ worlds R p U d := by
  rintro ⟨x,b⟩ e
  exact mem_worlds.mpr ⟨(mem_worlds.mp e).1, covers_iff.mp h _ _ (mem_worlds.mp e).2⟩

theorem Covers.bennett_le (h : Covers R p s d) :
    bennettWeakness (worlds R p U s) ≤ bennettWeakness (worlds R p U d) :=
  card_le_card h.worlds_subset

/-- Only attained prices of feasible witnesses in the original menu
need to occur among the observed budgets. -/
theorem bennett_iff (hd : d ⊆ s)
    (rich : ∀ w ∈ s, ∀ x, R w x → (x,p w x) ∈ U) :
    bennettWeakness (worlds R p U d) = bennettWeakness (worlds R p U s) ↔
      Covers R p s d := by
  have back : Covers R p d s := .of_subset hd
  refine ⟨fun h w hw x hx => ?_, fun h => le_antisymm back.bennett_le h.bennett_le⟩
  have e : worlds R p U d = worlds R p U s :=
    eq_of_subset_of_card_le back.worlds_subset h.ge
  have mem : (x,p w x) ∈ worlds R p U s :=
    mem_worlds.mpr ⟨rich w hw x hx, w, hw, hx, le_rfl⟩
  rw [← e] at mem
  exact (mem_worlds.mp mem).2

/-- A canonical finite collection on finite continuation types. -/
noncomputable def probes [Fintype X] (p : W → X → P) (s : Finset W) :=
  (s ×ˢ univ).image fun z => (z.2, p z.1 z.2)

theorem probes_iff [Fintype X] (hd : d ⊆ s) :
    bennettWeakness (worlds R p (probes p s) d) =
      bennettWeakness (worlds R p (probes p s) s) ↔ Covers R p s d := by
  apply bennett_iff hd
  intro w hw x _
  exact mem_image.mpr ⟨(w,x), mem_product.mpr ⟨hw, mem_univ _⟩, rfl⟩

theorem equal_count_different_worlds :
    let U : Finset (Bool × ℕ) := {(true,0),(false,0)}
    let R : Bool → Bool → Prop := Eq
    let p : Bool → Bool → ℕ := fun _ _ => 0
    bennettWeakness (worlds R p U {true}) = bennettWeakness (worlds R p U {false}) ∧
      ¬ Covers R p {true} {false} := by
  intro U R p
  have e (w : Bool) : worlds R p U {w} = {(w,0)} := by
    ext ⟨x,b⟩
    rw [mem_worlds]
    cases w <;> cases x <;> simp [U, Within, R, p]
  rw [e, e]
  refine ⟨by simp [bennettWeakness], fun h => ?_⟩
  obtain ⟨v, hv, ok, _⟩ := h true (by simp) true rfl
  simp [R, mem_singleton.mp hv] at ok

section Scores
variable [CompleteLattice Q]

noncomputable def score (R : W → X → Prop) (p : W → X → P) (s : Finset W)
    (x : X) (f : P → Q) :=
  ⨆ w ∈ s, ⨆ (_ : R w x), f (p w x)

omit [Preorder P] in
theorem le_score {w : W} {x : X} {f : P → Q} (hw : w ∈ s) (e : R w x) :
    f (p w x) ≤ score R p s x f :=
  le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le e le_rfl))

theorem Covers.score_le (h : Covers R p s d) (x : X) {f : P → Q} (anti : Antitone f) :
    score R p s x f ≤ score R p d x f := by
  refine iSup_le fun w => iSup_le fun hw => iSup_le fun e => ?_
  obtain ⟨v, hv, ok, le⟩ := h w hw x e
  exact (anti le).trans (le_score hv ok)

/-- A single nontrivial lattice suffices provided all antitone probes
are allowed. Threshold indicators already separate failures. -/
theorem covers_iff_scores (Q : Type*) [CompleteLattice Q] [Nontrivial Q] :
    Covers R p s d ↔ ∀ x (f : P → Q), Antitone f →
      score R p s x f ≤ score R p d x f := by
  refine ⟨fun h x _ => h.score_le x, fun h w hw x hx => ?_⟩
  let f : P → Q := fun a => if a ≤ p w x then ⊤ else ⊥
  have anti : Antitone f := by
    intro a b le
    by_cases ok : b ≤ p w x
    · simp [f, ok, le.trans ok]
    · simp [f, ok]
  by_contra! fail
  have low : score R p d x f ≤ ⊥ := by
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun e => ?_
    simp [f, fail v hv e]
  have bad := (le_score (p := p) (f := f) hw hx).trans ((h x f anti).trans low)
  simp [f] at bad

end Scores

end Mettapedia.Combinatorics.WitnessRigidity.Priced
