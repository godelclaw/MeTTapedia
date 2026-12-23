import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportClassify

/-!
# Exact threshold for what bounded uniform tests guarantee, even against weighted tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


def critical (k : ℕ) := 2 * ((k:ℝ)-1) / k

theorem approach {k : ℕ} (hk : 1 < k) {c : ℝ} (hc : c < critical k) :
    ∃ r : ℕ, 0 < r ∧ (size k r : ℝ) * c < numerator k r := by
  have hn : (0:ℝ) < k := by positivity
  have ht := (lt_div_iff₀ hn).mp hc
  have hp := sub_pos.mpr ht
  obtain ⟨n,hn'⟩ := exists_nat_gt (c / (2 * ((k:ℝ)-1) - c*k))
  have hh := (div_lt_iff₀ hp).mp (hn'.trans (show (n:ℝ) < ↑(n+1 : ℕ) by simp))
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  simp only [numerator,size,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at *
  linarith

theorem pairs_reading {I X : Type*} (σ : Palette I X) (i : I) : Pairs (reading σ i) := by
  intro x y z hy hz h h'
  exact ((two_points σ i x y).mp h |>.resolve_left hy).symm.trans
    ((two_points σ i x z).mp h' |>.resolve_left hz)

variable (I : Type) [Fintype I]

def UniformGuarantee (c : ℝ) :=
  ∃ M : ℕ, ∀ (X : Type) [Fintype X] (Z : I → Type) (f : ∀ i, X → Z i),
    (∀ i, Pairs (f i)) → ∀ p q, Law p → Law q →
    saving (errors f f) p q = (Fintype.card I : ℝ)-1 →
      ∃ s t : Finset X, s.Nonempty ∧ s.card = t.card ∧ s.card ≤ M ∧
        c ≤ saving (errors f f) (uniform s) (uniform t)

def WeightedGuarantee (c : ℝ) :=
  ∃ M : ℕ, ∀ (X : Type) [Fintype X] (Z : I → Type) (f : ∀ i, X → Z i),
    (∀ i, Pairs (f i)) → ∀ p q, Law p → Law q →
    saving (errors f f) p q = (Fintype.card I : ℝ)-1 →
      ∃ u v, Law u ∧ Law v ∧ min (live u).card (live v).card ≤ M ∧
        c ≤ saving (errors f f) u v

variable {I} {c : ℝ}

theorem guaranteed (hk : 1 < Fintype.card I) (hc : c < critical (Fintype.card I)) :
    UniformGuarantee I c := by
  obtain ⟨r,hr,he⟩ := approach hk hc
  refine ⟨budget (Fintype.card I) r,?_⟩
  intro X hX Z f hf p q hp hq hs
  obtain ⟨s,t,hn,ht,hl,hh⟩ := pairs_lower hp hq hk hf hs hr
  exact ⟨s,t,hn,ht,hl,le_of_mul_le_mul_left (he.le.trans hh)
    (by unfold size; positivity)⟩

theorem UniformGuarantee.weighted (h : UniformGuarantee I c) :
    WeightedGuarantee I c := by
  obtain ⟨M,hm⟩ := h
  refine ⟨M,?_⟩
  intro X hX Z f hf p q hp hq hs
  obtain ⟨s,t,hn,ht,hl,hh⟩ := hm X Z f hf p q hp hq hs
  exact ⟨_,_,uniform_law hn,uniform_law (card_pos.mp (ht ▸ card_pos.mpr hn : 0 < t.card)),
    min_le_of_left_le (by rw [live_uniform]; exact hl),hh⟩

theorem WeightedGuarantee.strict (hk : 1 < Fintype.card I) (h : WeightedGuarantee I c) :
    c < critical (Fintype.card I) := by
  obtain ⟨M,hm⟩ := h
  obtain ⟨X,hX,hx,σ,hf,hl⟩ := obstruction I hk (M+1)
  obtain ⟨u,v,hu,hv,hh,he⟩ := hm (Bool × X) (fun _ => X) (reading σ)
    (pairs_reading σ) _ _ (side_law _) (side_law _) hf
  have hb := hl _ (Nat.succ_pos M) le_rfl _ _ hu hv (hh.trans (Nat.le_succ M))
  have hn : (1:ℝ) < Fintype.card I := by exact_mod_cast hk
  apply (lt_div_iff₀' (by linarith : (0:ℝ) < Fintype.card I)).mpr
  apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left he (by positivity)).trans hb)
  rw [mul_comm 2]
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) (sub_pos.mpr hn)

theorem uniform_iff (hk : 1 < Fintype.card I) :
    UniformGuarantee I c ↔ c < critical (Fintype.card I) :=
  ⟨fun h => h.weighted.strict hk,guaranteed hk⟩

theorem weighted_iff (hk : 1 < Fintype.card I) :
    WeightedGuarantee I c ↔ c < critical (Fintype.card I) :=
  ⟨fun h => h.strict hk,fun h => (guaranteed hk h).weighted⟩

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
