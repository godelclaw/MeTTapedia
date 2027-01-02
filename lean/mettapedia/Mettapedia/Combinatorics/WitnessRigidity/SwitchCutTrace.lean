import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutBasis

/-!
# Shared state and recombination

A trace records exactly the information which must agree before the
two halves of two valid histories can be spliced. We count only the
traces attained by valid histories. A representative per trace exhibits
an identity minor and spans every nonzero row.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

variable {I E T K : Type*} [DecidableEq I]
  {P : (I → E) → Prop} {s : Finset I} {τ : (I → E) → T}

def Separates (P : (I → E) → Prop) (s : Finset I) (τ : (I → E) → T) :=
  ∀ p, P p → ∀ q, P q → (P (mix s p q) ↔ τ p = τ q)

def accepts (P : (I → E) → Prop) (s : Finset I) (p q : I → E) := P (mix s p q)

theorem mix_self (s : Finset I) (p : I → E) : mix s p p = p := by
  funext i
  by_cases e : i ∈ s <;> simp [mix,e]

theorem mix_left (s : Finset I) (p q r : I → E) :
    mix s (mix s p q) r = mix s p r := by
  funext i
  by_cases e : i ∈ s <;> simp [mix,e]

theorem mix_right (s : Finset I) (p q r : I → E) :
    mix s p (mix s q r) = mix s p r := by
  funext i
  by_cases e : i ∈ s <;> simp [mix,e]

theorem Separates.row (h : Separates P s τ) {p q : I → E}
    (hp : P p) (hq : P q) (e : τ p = τ q) (r : I → E) :
    P (mix s p r) ↔ P (mix s q r) := by
  have move (u v : I → E) (hu : P u) (hv : P v) (eq : τ u = τ v) (ok : P (mix s u r)) :
      P (mix s v r) := by
    have same := (h u hu _ ok).mp (by rwa [mix_right])
    have goal := (h v hv _ ok).mpr (eq.symm.trans same)
    rwa [mix_right] at goal
  exact ⟨move p q hp hq e,move q p hq hp e.symm⟩

variable [Fintype I] [Fintype E]

noncomputable def traces (P : (I → E) → Prop) (τ : (I → E) → T) : Finset T :=
  (univ.filter P).image τ

theorem mem_traces {x : T} : x ∈ traces P τ ↔ ∃ p, P p ∧ τ p = x := by
  simp [traces]

noncomputable def pick (P : (I → E) → Prop) (τ : (I → E) → T) (x : traces P τ) : I → E :=
  Classical.choose (mem_traces.mp x.property)

theorem pick_spec (x : traces P τ) : P (pick P τ x) ∧ τ (pick P τ x) = x.val :=
  Classical.choose_spec (mem_traces.mp x.property)

theorem Separates.diag (h : Separates P s τ) (x y : traces P τ) :
    accepts P s (pick P τ x) (pick P τ y) ↔ x = y := by
  rw [accepts,h _ (pick_spec x).1 _ (pick_spec y).1, (pick_spec x).2,
    (pick_spec y).2, Subtype.val_inj]

noncomputable def indicator (K : Type*) [Zero K] [One K] (P : (I → E) → Prop)
    (p : I → E) : K := if P p then 1 else 0

theorem Separates.rank (h : Separates P s τ) (K : Type*) [Field K] :
    (cut (indicator K P) s).rank = (traces P τ).card := by
  let M := cut (indicator K P) s
  have minor : M.submatrix (pick P τ) (pick P τ) = 1 := by
    ext x y
    have iff := h.diag x y
    unfold accepts at iff
    simp [M,cut,indicator,Matrix.one_apply,iff]
  have low := rank_submatrix_le M (pick P τ) (pick P τ)
  rw [minor,rank_one,Fintype.card_coe] at low
  refine le_antisymm ?_ low
  change M.rank ≤ _
  rw [← ColourCut.sample_rows M (pick P τ)]
  · simpa only [Fintype.card_coe] using (rank_le_card_height (M.submatrix (pick P τ) id))
  intro p q nz
  have ok : P (mix s p q) := by simpa [M,cut,indicator] using nz
  let x : traces P τ := ⟨τ (mix s p q), mem_traces.mpr ⟨_,ok,rfl⟩⟩
  refine ⟨x,?_⟩
  funext r
  have same := h.row (pick_spec x).1 ok (pick_spec x).2 r
  rw [mix_left] at same
  simp [M,cut,indicator,same]

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
