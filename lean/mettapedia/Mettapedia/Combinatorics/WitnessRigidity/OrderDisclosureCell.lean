import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureFace

/-!
# Affine sign transcripts persist under short extensions within a face
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

def sign (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

def Small (P : ℝ → Prop) := ∃ b : ℝ, 0 < b ∧ ∀ u, 0 < u → u ≤ b → P u

theorem Small.both {P Q : ℝ → Prop} (hp : Small P) (hq : Small Q) :
    Small (fun u => P u ∧ Q u) := by
  obtain ⟨b,hb,h⟩ := hp
  obtain ⟨c,hc,g⟩ := hq
  exact ⟨min b c,lt_min hb hc,fun u hu he =>
    ⟨h u hu (le_min_iff.mp he).1,g u hu (le_min_iff.mp he).2⟩⟩

theorem all_small {J : Type*} [Fintype J] {P : J → ℝ → Prop}
    (h : ∀ i, Small (P i)) : Small (fun u => ∀ i, P i u) := by
  have hh (s : Finset J) : Small (fun u => ∀ i ∈ s, P i u) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | insert i s _ ih => simpa only [forall_mem_insert] using (h i).both ih
  simpa using hh univ

theorem positive_near {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Small (fun u => 0 < a + u * b) := by
  by_cases hb : b < 0
  · have hc : 0 < -b := neg_pos.mpr hb
    refine ⟨(a/2)/(-b),div_pos (half_pos ha) hc,fun u _ hu => ?_⟩
    have hh := (le_div_iff₀ hc).mp hu
    linarith
  exact ⟨1,one_pos,fun _ hu _ => add_pos_of_pos_of_nonneg ha
    (mul_nonneg hu.le (not_lt.mp hb))⟩

theorem sign_near {a b : ℝ} (h : sign a = sign b) :
    Small (fun u => sign (a + u * (a - b)) = sign a) := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · obtain ⟨c,hc,hg⟩ := positive_near (neg_pos.mpr ha) (-(a-b))
    refine ⟨c,hc,fun u hu he => ?_⟩
    have hh : a + u * (a - b) < 0 := by linarith [hg u hu he]
    simp [sign,ha,hh]
  · have hb : b = 0 := by
      by_contra hn
      by_cases hl : b < 0 <;> norm_num [sign,hn,hl] at h
      contradiction
    exact ⟨1,one_pos,by simp [hb]⟩
  obtain ⟨c,hc,hg⟩ := positive_near ha (a-b)
  refine ⟨c,hc,fun u hu he => ?_⟩
  have hh := hg u hu he
  simp [sign,ha.not_gt,ha.ne',hh.not_gt,hh.ne']

/-- Each transcript is exactly the set of positive budgets passing its affine
sign checks. The functions may depend on the entire transcript. -/
structure Cells (I Z J : Type*) where
  tag : (I → ℝ) → Z
  probe : Z → J → (I → ℝ) → ℝ
  read : Z → J → Fin 3
  affine : ∀ z j x y u, probe z j (extend x y u) =
    probe z j x + u * (probe z j x - probe z j y)
  exact_tag : ∀ z x, (∀ i, 0 < x i) →
    (tag x = z ↔ ∀ j, sign (probe z j x) = read z j)

variable {Z J : Type*} [Fintype J]

omit [Fintype I] [Fintype J] in
theorem Cells.near (C : Cells I Z J) {x y : I → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (h : C.tag x = C.tag y) (j : J) :
    Small (fun u => sign (C.probe (C.tag x) j (extend x y u)) = C.read (C.tag x) j) := by
  have hp := (C.exact_tag _ x hx).mp rfl j
  have hq := (C.exact_tag _ y hy).mp h.symm j
  obtain ⟨b,hb,hh⟩ := sign_near (hp.trans hq.symm)
  exact ⟨b,hb,fun u hu he => by dsimp only; rw [C.affine]; exact (hh u hu he).trans hp⟩

theorem Cells.extend_tag (C : Cells I Z J) {x y : I → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (h : C.tag x = C.tag y) :
    ∃ u : ℝ, 0 < u ∧ (∀ i, 0 < extend x y u i) ∧ C.tag (extend x y u) = C.tag x := by
  have hp := all_small (fun i => positive_near (hx i) (x i - y i))
  have hg := all_small (C.near hx hy h)
  obtain ⟨b,hb,hh⟩ := hp.both hg
  obtain ⟨h₁,h₂⟩ := hh b hb le_rfl
  exact ⟨b,hb,h₁,(C.exact_tag _ _ h₁).mpr h₂⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
