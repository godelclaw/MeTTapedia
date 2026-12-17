import SevenSites
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Rational span under deletion

The six-site hypotheses concern *sets* of signed words in slope order
(-1,0,1). The incidence count uses multiplicities and labels its neutral
letter 0. Tightness implies injectivity after contraction, which licenses
the change of counting measure.
-/

namespace SignedFaces.Incidence

open Finset

abbrev Words (n : ℕ) := Fin n → Letter
def slope (u : Letter) : ℚ := (u.val : ℚ) - 1
def wt {n} (z : Words n) := (univ.filter fun i => z i ≠ 1).card
def allowed (c : ℚ) := c ≠ -3 ∧ c ≠ -1 ∧ c ≠ 1 ∧ c ≠ 3

def face {n} (z : Words n) (X : Fin n → ℚ) := ∏ j, (1 + slope (z j) * X j)

def Span {n} (S : Finset (Words n)) (c : ℚ) : Prop :=
  ∃ a : Words n → ℚ, ∀ X : Fin n → ℚ, (∑ z ∈ S, a z * face z X) = (∏ j, X j) + c

def keep {n} (S : Finset (Words n)) (i : Fin n) (a : Letter) :=
  S.filter fun z => z i ≠ a

def eraseSite {n} (i : Fin (n+1)) (z : Words (n+1)) : Words n := z ∘ i.succAbove

def drop {n} (S : Finset (Words (n+1))) (i : Fin (n+1)) (a : Letter) :=
  (keep S i a).image (eraseSite i)

theorem shift {c : ℚ} (h : allowed c) (a : Letter) : allowed (-(slope a)*c) := by
  have neg : allowed (-c) := by
    obtain ⟨p,q,r,s⟩ := h
    exact ⟨fun e => s (by rw [← neg_neg c, e, neg_neg]),
      fun e => r (by rw [← neg_neg c, e, neg_neg]),
      fun e => q (by rw [← neg_neg c, e]),
      fun e => p (by rw [← neg_neg c, e])⟩
  have z : allowed 0 := by unfold allowed; decide
  fin_cases a <;> norm_num [slope] <;> assumption

variable {n : ℕ} {S : Finset (Words (n+1))} {c : ℚ}

/-- Extract the coefficient of Xᵢ, then subtract the omitted slope times
the constant term. Sum coefficients over each fibre before taking the span. -/
theorem grouped {b : Words (n+1) → ℚ}
    (hb : ∀ X, (∑ z ∈ S, b z * face z X) = (∏ j, X j) + c)
    (i : Fin (n+1)) (a : Letter) (X : Fin n → ℚ) :
    (∑ u ∈ drop S i a, (∑ z ∈ keep S i a with eraseSite i z = u,
      b z * (slope (z i) - slope a)) * face u X) = (∏ j, X j) + -(slope a)*c := by
  let f (z : Words (n+1)) := b z * (slope (z i) - slope a)
  let insertAt (v : ℚ) := Fin.insertNth (α := fun _ => ℚ) i v X
  have eval (v : ℚ) :
      ∑ z ∈ S, b z * ((1 + slope (z i) * v) * face (eraseSite i z) X) =
        v * (∏ j, X j) + c := by
    have e := hb (insertAt v)
    rw [Fin.prod_univ_succAbove (insertAt v) i] at e
    unfold face at e
    simp_rw [fun z : Words (n+1) =>
      Fin.prod_univ_succAbove (fun j => 1 + slope (z j) * insertAt v j) i] at e
    simpa [insertAt, face, eraseSite] using e
  have maps : ∀ z ∈ keep S i a, eraseSite i z ∈ drop S i a :=
    fun _ hz => mem_image_of_mem _ hz
  calc
    _ = ∑ z ∈ keep S i a, f z * face (eraseSite i z) X := by
      rw [← sum_fiberwise_of_maps_to maps]
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = (∑ z ∈ S, b z * ((1 + slope (z i) * 1) * face (eraseSite i z) X)) -
        (1 + slope a) * (∑ z ∈ S, b z * ((1 + slope (z i) * 0) * face (eraseSite i z) X)) := by
      rw [keep, sum_filter, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      by_cases e : z i = a <;> simp [e, f] <;> ring
    _ = _ := by rw [eval 1, eval 0]; ring

theorem contraction (h : Span S c) (i : Fin (n+1)) (a : Letter) :
    Span (drop S i a) (-(slope a)*c) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨fun u => ∑ z ∈ keep S i a with eraseSite i z = u, b z * (slope (z i) - slope a),
    grouped hb i a⟩

/-- If the lower bound is attained before merging, no two surviving
words can coalesce. -/
theorem distinct {U : Finset (Words (n+1))} {i : Fin (n+1)} {a : Letter}
    (h : (keep U i a).card ≤ (drop U i a).card) :
    Set.InjOn (eraseSite i) ↑(keep U i a) :=
  card_image_iff.mp (Nat.le_antisymm card_image_le h)

def flip (z : Word) : Word := fun i => Equiv.swap 0 1 (z i)
theorem flip_inj : Function.Injective flip := fun _ _ e =>
  funext fun i => (Equiv.swap (0 : Letter) 1).injective (congrFun e i)

theorem flip_ne (w : Word) (i : Site) (a : Letter) :
    flip w i ≠ (Equiv.swap 0 1) a ↔ w i ≠ a :=
  not_congr (Equiv.injective _).eq_iff

theorem flip_width (w : Word) (i : Fin (6+1)) :
    away (flip w) i = wt (eraseSite i w) := by
  unfold away width
  rw [Fin.sum_univ_succAbove _ i, Nat.add_sub_cancel_left]
  have e (j : Fin 6) : flip w (i.succAbove j) ≠ 0 ↔ eraseSite i w j ≠ 1 := by
    simpa [eraseSite] using flip_ne w (i.succAbove j) 1
  simp only [bit, e, sum_boole, Nat.cast_id, wt]

variable {T : Finset Word}

theorem kept_count (T : Finset Word) (i : Site) (a : Letter) :
    length (T.image flip) i (Equiv.swap 0 1 a) = (keep T i a).card := by
  unfold length keep
  rw [sum_image flip_inj.injOn]
  simp only [flip_ne, sum_boole, Nat.cast_id]

theorem projected_count (i : Site) (a : Letter) (k : ℕ)
    (le : (keep T i a).card ≤ (drop T i a).card) :
    projected (T.image flip) i (Equiv.swap 0 1 a) k =
      ((drop T i a).filter fun z => wt z = k).card := by
  have e : (∑ z ∈ drop T i a, if wt z = k then 1 else 0 : ℕ) =
      ((drop T i a).filter fun z => wt z = k).card := by simp
  rw [← e, drop, sum_image (distinct le), keep, sum_filter, projected, sum_image flip_inj.injOn]
  apply sum_congr rfl
  intro z _
  simp only [flip_width, flip_ne, ite_and]

def Profiles : Prop :=
  ∀ (d : ℚ) (U : Finset (Words 6)), allowed d → Span U d → 23 ≤ U.card ∧
    (U.card = 23 → (∀ z ∈ U, wt z ≠ 4 ∧ wt z ≠ 5) ∧
      (((U.filter fun z => wt z = 6).card = 8 ∧ (U.filter fun z => wt z = 3).card = 8) ∨
       ((U.filter fun z => wt z = 6).card = 16 ∧ (U.filter fun z => wt z = 3).card = 0)) ∧
      (d = 0 → (fun _ => 1) ∈ U))

/-- Only bounds on the full and triple layers are needed, and the
triple bound applies only in the smaller full layers. -/
def SizeBounds : Prop :=
  ∀ (d : ℚ) (U : Finset (Words 6)), allowed d → Span U d → 23 ≤ U.card ∧
    (U.card = 23 → (∀ z ∈ U, wt z ≠ 4 ∧ wt z ≠ 5) ∧
      (U.filter fun z => wt z = 6).card ≤ 16 ∧
      ((U.filter fun z => wt z = 6).card ≤ 12 →
        (U.filter fun z => wt z = 6).card ≤ 8 ∧ (U.filter fun z => wt z = 3).card ≤ 8))

theorem sizes_imply {extra : Site → Prop} (p : SizeBounds) (hc : allowed c) (h : Span T c)
    (cert : ∀ i, (drop T i 1).card = 23 → (keep T i 1).card ≤ (drop T i 1).card → extra i) :
    WidthProfile (T.image flip) extra := by
  have six (i : Site) (a : Letter) := p _ _ (shift hc a) (contraction h i a)
  have size (i : Site) (a : Letter)
      (e : length (T.image flip) i (Equiv.swap 0 1 a) = 23) :
      (drop T i a).card = 23 ∧ (keep T i a).card ≤ (drop T i a).card := by
    rw [kept_count] at e
    have cap : (drop T i a).card ≤ (keep T i a).card := card_image_le
    have := (six i a).1
    omega
  constructor
  · intro i b
    obtain ⟨a,rfl⟩ := (Equiv.swap (0 : Letter) 1).surjective b
    rw [kept_count]
    exact (six i a).1.trans card_image_le
  · intro i b e w hw ne
    obtain ⟨a,rfl⟩ := (Equiv.swap (0 : Letter) 1).surjective b
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have u : eraseSite i z ∈ drop T i a :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hz,(flip_ne z i a).mp ne⟩)
    have := ((six i a).2 (size i a e).1).1 _ u
    have cap : wt (eraseSite i z) ≤ 6 := (card_filter_le _ _).trans (by simp)
    rw [flip_width]
    omega
  · intro i b e
    obtain ⟨a,rfl⟩ := (Equiv.swap (0 : Letter) 1).surjective b
    obtain ⟨eq,le⟩ := size i a e
    rw [projected_count i a 6 le]
    exact ((six i a).2 eq).2.1
  · intro i b e
    obtain ⟨a,rfl⟩ := (Equiv.swap (0 : Letter) 1).surjective b
    obtain ⟨eq,le⟩ := size i a e
    rw [projected_count i a 6 le, projected_count i a 3 le]
    exact ((six i a).2 eq).2.2
  · intro i e
    have z : Equiv.swap (0 : Letter) 1 1 = 0 := by simp
    rw [← z] at e
    exact cert i (size i 1 e).1 (size i 1 e).2

theorem profiles_imply (p : Profiles) (hc : allowed c) (h : Span T c) :
    Profile (T.image flip) := by
  refine sizes_imply ?_ hc h ?_
  · intro d U hd hu
    obtain ⟨floor,g⟩ := p _ _ hd hu
    refine ⟨floor,fun e => ⟨(g e).1,?_⟩⟩
    have := (g e).2.1
    omega
  · intro i eq le
    have z : Equiv.swap (0 : Letter) 1 1 = 0 := by simp
    rw [← z]
    have u := ((p _ _ (shift hc 1) (contraction h i 1)).2 eq).2.2 (by norm_num [slope])
    rw [projected_count i 1 0 le]
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨u,by simp [wt]⟩⟩

theorem seven_of_six (p : Profiles) (hc : allowed c) (h : Span T c) : 36 ≤ T.card :=
  (seven_sites (profiles_imply p hc h)).trans card_image_le

end SignedFaces.Incidence

#print axioms SignedFaces.Incidence.seven_of_six

open Finset Classical in
/-- The conditional inequality, with the six-site hypotheses expanded. -/
theorem SignedFaces.conditional_bound :
    let W := fun n : ℕ => Fin n → Fin 3
    let slope := fun u : Fin 3 => (u.val : ℚ) - 1
    let wt := fun {n : ℕ} (z : W n) => (univ.filter fun i : Fin n => z i ≠ 1).card
    let Span := fun (n : ℕ) (S : Finset (W n)) (c : ℚ) =>
      ∃ a : W n → ℚ, ∀ X : Fin n → ℚ, (∑ z ∈ S, a z * ∏ i : Fin n, (1 + slope (z i) * X i)) =
        (∏ i : Fin n, X i) + c
    let allowed := fun c : ℚ => c ≠ -3 ∧ c ≠ -1 ∧ c ≠ 1 ∧ c ≠ 3
    (∀ (d : ℚ) (T : Finset (W 6)), allowed d → Span 6 T d → 23 ≤ T.card ∧
      (T.card = 23 → (∀ z ∈ T, wt z ≠ 4 ∧ wt z ≠ 5) ∧
       (((T.filter fun z => wt z = 6).card = 8 ∧ (T.filter fun z => wt z = 3).card = 8) ∨
        ((T.filter fun z => wt z = 6).card = 16 ∧ (T.filter fun z => wt z = 3).card = 0)) ∧
       (d = 0 → (fun _ : Fin 6 => (1 : Fin 3)) ∈ T))) →
      ∀ (c : ℚ) (S : Finset (W 7)), allowed c → Span 7 S c → 36 ≤ S.card := by
  intro _ _ _ _ _ profiles c S allowedC span
  exact SignedFaces.Incidence.seven_of_six profiles allowedC span

#print axioms SignedFaces.conditional_bound
