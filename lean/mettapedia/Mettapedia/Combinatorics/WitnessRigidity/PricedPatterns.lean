import Mettapedia.Combinatorics.WitnessRigidity.Priced
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.Pigeonhole

/-!
# Ordered blocks and triangular submatrices

Use witnesses as rows and continuations as columns. Each selected entry
lies on the diagonal. In increasing order of price, entries above the
diagonal vanish, as do the other entries of each diagonal price block.
The converses assign prices only to selected rows and extend arbitrarily.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset
variable {W X P I : Type*} {R : W → X → Prop} {s t : Finset W} {n k r : ℕ}

/-- A prescribed set of row-column comparisons must see an identity matrix.
The relations below always include the diagonal. -/
def Pattern (R : W → X → Prop) (t : Finset W) (w : I → W) (x : I → X)
    (test : I → I → Prop) :=
  Function.Injective w ∧ (∀ i, w i ∈ t) ∧ (∀ i, R (w i) (x i)) ∧
    ∀ i j, test i j → R (w i) (x j) → i = j

def Induced (R : W → X → Prop) (t : Finset W) (n : ℕ) :=
  ∃ (w : Fin n → W) (x : Fin n → X), Pattern R t w x (fun _ _ => True)

def Blocks (R : W → X → Prop) (t : Finset W) (n k : ℕ) :=
  ∃ (c : Fin n → Fin k) (w : Fin n → W) (x : Fin n → X),
    Monotone c ∧ Pattern R t w x (fun i j => c i ≤ c j)

def Triangular (R : W → X → Prop) (t : Finset W) (n : ℕ) :=
  ∃ (w : Fin n → W) (x : Fin n → X), Pattern R t w x (· ≤ ·)

theorem Pattern.weaken {w : I → W} {x : I → X} {a b : I → I → Prop}
    (h : Pattern R t w x a) (sub : ∀ i j, b i j → a i j) : Pattern R t w x b :=
  ⟨h.1, h.2.1, h.2.2.1, fun i j hb => h.2.2.2 i j (sub i j hb)⟩

theorem Pattern.columns {w : I → W} {x : I → X} {a : I → I → Prop}
    (h : Pattern R t w x a) (total : ∀ i j, a i j ∨ a j i) :
    Function.Injective x := by
  intro i j e
  rcases total i j with hij | hji
  · exact h.2.2.2 i j hij (e ▸ h.2.2.1 i)
  · exact (h.2.2.2 j i hji (e.symm ▸ h.2.2.1 j)).symm

/-- Continuation-independent prices. -/
def fixed (p : W → P) (w : W) (_ : X) := p w

noncomputable def freeWidth (R : W → X → Prop) (t : Finset W) :=
  width R (fun _ _ => (0 : ℕ)) t

theorem card_le_width [Preorder P] {p : W → X → P} (hs : s ⊆ t) (h : Private R p s) :
    s.card ≤ width R p t :=
  width_le_iff.mp le_rfl s hs h

theorem le_width_iff [Preorder P] {p : W → X → P} :
    n ≤ width R p t ↔ ∃ s ⊆ t, s.card = n ∧ Private R p s := by
  constructor
  · intro hn
    obtain ⟨s, hs, hp, eq⟩ := width_attained R p t
    obtain ⟨d, hd, he⟩ := exists_subset_card_eq (hn.trans_eq eq.symm)
    exact ⟨d, hd.trans hs, he, hp.mono hd⟩
  · rintro ⟨s, hs, rfl, hp⟩
    exact card_le_width hs hp

theorem Pattern.le_width [Fintype I] [Preorder P] {p : W → P}
    {w : I → W} {x : I → X}
    (h : Pattern R t w x (fun i j => p (w i) ≤ p (w j))) :
    Fintype.card I ≤ width R (fixed p) t := by
  classical
  apply le_width_iff.mpr
  refine ⟨univ.image w, image_subset_iff.mpr (fun i _ => h.2.1 i),
    (card_image_of_injective _ h.1).trans card_univ, ?_⟩
  intro v hv
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  refine ⟨x j, h.2.2.1 j, fun u hu e le => ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  exact congrArg w (h.2.2.2 i j le e)

theorem Pattern.realize [Fintype I] [Preorder P] [Nonempty P] {c : I → P}
    {w : I → W} {x : I → X}
    (h : Pattern R t w x (fun i j => c i ≤ c j)) :
    ∃ p : W → P, Fintype.card I ≤ width R (fixed p) t := by
  classical
  let p := Function.extend w c (fun _ => Classical.arbitrary P)
  refine ⟨p, Pattern.le_width (w := w) (x := x) ?_⟩
  exact h.weaken fun i j e => by simpa only [p, h.1.extend_apply] using e

/-- Sort a private family, keeping the column chosen for each witness. -/
theorem sorted_pattern [LinearOrder P] {p : W → P}
    (h : n ≤ width R (fixed p) t) :
    ∃ (w : Fin n → W) (x : Fin n → X), Monotone (p ∘ w) ∧
      Pattern R t w x (fun i j => p (w i) ≤ p (w j)) := by
  obtain ⟨s, hs, card, priv⟩ := le_width_iff.mp h
  let e : Fin n ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let v : Fin n → W := fun i => e i
  let σ := Tuple.sort (p ∘ v)
  let w := v ∘ σ
  have inj : Function.Injective w := (Subtype.val_injective.comp e.injective).comp σ.injective
  have mem : ∀ i, w i ∈ s := fun i => (e (σ i)).property
  choose x diag uniq using fun i => priv (w i) (mem i)
  exact ⟨w, x, Tuple.monotone_sort (p ∘ v), inj, fun i => hs (mem i), diag,
    fun i j le hij => inj (uniq j (w i) (mem i) hij le)⟩

theorem constant_iff [Preorder P] (b : P) :
    n ≤ width R (fun _ _ => b) t ↔ Induced R t n := by
  constructor
  · intro h
    obtain ⟨s, hs, card, priv⟩ := le_width_iff.mp h
    let e : Fin n ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using card)).symm
    let w : Fin n → W := fun i => e i
    have inj : Function.Injective w := Subtype.val_injective.comp e.injective
    choose x diag uniq using fun i => priv (w i) (e i).property
    exact ⟨w, x, inj, fun i => hs (e i).property, diag,
      fun i j _ hij => inj (uniq j (w i) (e i).property hij le_rfl)⟩
  · rintro ⟨w, x, h⟩
    rw [← Fintype.card_fin n]
    exact (h.weaken (b := fun _ _ => b ≤ b) (fun _ _ _ => trivial)).le_width
        (p := fun _ => b)

theorem free_iff : n ≤ freeWidth R t ↔ Induced R t n :=
  constant_iff (0 : ℕ)

theorem blocks_iff [NeZero k] :
    Blocks R t n k ↔ ∃ p : W → Fin k, n ≤ width R (fixed p) t := by
  constructor
  · rintro ⟨c, w, x, _, h⟩
    simpa only [Fintype.card_fin] using h.realize (c := c)
  · rintro ⟨p, h⟩
    obtain ⟨w, x, mono, mat⟩ := sorted_pattern h
    exact ⟨p ∘ w, w, x, mono, mat⟩

theorem Blocks.triangular (h : Blocks R t n k) : Triangular R t n := by
  obtain ⟨_, w, x, mono, mat⟩ := h
  exact ⟨w, x, mat.weaken fun _ _ hij => mono hij⟩

theorem triangular_of_le [LinearOrder P] {p : W → P}
    (h : n ≤ width R (fixed p) t) : Triangular R t n := by
  obtain ⟨w, x, mono, mat⟩ := sorted_pattern h
  exact ⟨w, x, mat.weaken fun _ _ hij => mono hij⟩

theorem triangular_iff :
    Triangular R t n ↔ ∃ p : W → ℕ, n ≤ width R (fixed p) t := by
  constructor
  · rintro ⟨w, x, mat⟩
    simpa only [Fintype.card_fin] using mat.realize (c := Fin.val)
  · rintro ⟨p, h⟩
    exact triangular_of_le h

theorem one_block_iff : Blocks R t n 1 ↔ Induced R t n := by
  constructor
  · rintro ⟨c, w, x, _, mat⟩
    exact ⟨w, x, mat.weaken fun i j _ => (Subsingleton.elim (c i) (c j)).le⟩
  · rintro ⟨w, x, h⟩
    exact ⟨fun _ => 0, w, x, monotone_const, h.weaken fun _ _ _ => trivial⟩

theorem singleton_blocks_iff : Blocks R t n n ↔ Triangular R t n :=
  ⟨Blocks.triangular, fun ⟨w,x,h⟩ => ⟨id, w, x, monotone_id, h⟩⟩

/-- The factor is the number of prices actually used. This upper bound
requires no comparability between different price levels. -/
theorem width_le_levels [Preorder P] [DecidableEq P] (p : W → P) :
    width R (fixed p) t ≤ (t.image p).card * freeWidth R t := by
  obtain ⟨s, hs, priv, eq⟩ := width_attained R (fixed p) t
  rw [← eq]
  by_contra! h
  obtain ⟨b, _, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun w hw => mem_image_of_mem p (hs hw)) h
  refine many.not_ge (card_le_width (s := s.filter (fun v => p v = b))
    ((filter_subset _ _).trans hs) ?_)
  intro w hw
  obtain ⟨hw, ew⟩ := mem_filter.mp hw
  obtain ⟨x, hx, hu⟩ := priv w hw
  refine ⟨x, hx, fun v hv he _ => ?_⟩
  obtain ⟨hv, ev⟩ := mem_filter.mp hv
  exact hu v hv he (ev.trans ew.symm).le

end Mettapedia.Combinatorics.WitnessRigidity.Priced
