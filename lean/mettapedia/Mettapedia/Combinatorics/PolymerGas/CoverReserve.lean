import Mettapedia.Combinatorics.PolymerGas.CoverPacking

/-!
# Local energy outside a priced family of boxes

Optimize the balance between keeping a local energy and covering its
support. A minimizing family leaves uniformly small energies outside.
On changing scale a maximal separated subfamily of the projected
centers suffices. This preserves the local estimate and also pays
for crowding, mergers and a decrease in the price.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox

variable {d b r s : ℕ} {n : Fin d → ℕ}

theorem maximal_net (r : ℕ) (S : Finset (Torus n)) :
    ∃ T ⊆ S, Apart r T ∧ ∀ x ∈ S, ∃ y ∈ T, x ∈ box r y := by
  obtain ⟨T,ht,ha,hc⟩ := packed r S
  refine ⟨T,ht,ha,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ T := fun h' => h x h' (center _ _)
  have he : Apart r (insert x T) := by
    intro u hu v hv hw
    rcases mem_insert.mp hu with hu'|hu'
    · subst u
      rcases mem_insert.mp hv with hv'|hv'
      · exact hv'.symm
      · exact (h v hv' (symm hw)).elim
    · rcases mem_insert.mp hv with hv'|hv'
      · subst v
        exact (h u hu' hw).elim
      · exact ha u hu' v hv' hw
  have hh := he.le (insert_subset hx ht)
  rw [card_insert_of_notMem hn, hc] at hh
  omega

def outside (r : ℕ) (H S : Finset (Torus n)) :=
  H.filter fun x => ∀ y ∈ S, x ∉ box r y

@[simp] theorem mem_outside {H S : Finset (Torus n)} {x : Torus n} :
    x ∈ outside r H S ↔ x ∈ H ∧ ∀ y ∈ S, x ∉ box r y := by simp [outside]

theorem outside_subset (H S : Finset (Torus n)) : outside r H S ⊆ H :=
  fun _ hx => (mem_outside.mp hx).1

theorem project_outside [NeZero b] [∀ i, NeZero (n i)]
    (a : Fine b n) (f : Torus n → Fine b n) (hf : ∀ x, cell a (f x) = x)
    {P Z : Finset (Fine b n)} {H Y : Finset (Torus n)}
    (hs : r + s ≤ b * (r-1)) (hr : 1 ≤ r)
    (hin : ∀ x ∈ H, box s (f x) ⊆ P)
    (hy : ∀ u ∈ Z.image (cell a), ∃ y ∈ Y, u ∈ box 1 y) :
    ∀ x ∈ outside r H Y, box s (f x) ⊆ outside r P Z := by
  intro x hx u hu
  obtain ⟨hx,hh⟩ := mem_outside.mp hx
  refine mem_outside.mpr ⟨hin x hx hu,?_⟩
  intro z hz hg
  obtain ⟨y,hy',hw⟩ := hy _ (mem_image_of_mem _ hz)
  have he := cell_box a (mono hs z (add hg (symm hu)))
  rw [hf] at he
  exact hh y hy' (mono (by omega : 1+(r-1) ≤ r) _ (add hw he))

namespace Packing.Budget

variable (q p : Budget) (b r : ℕ) [∀ i, NeZero (n i)]
    (H : Finset (Torus n)) (f : Torus n → ℝ)

def expense (S : Finset (Torus n)) :=
  (∑ x ∈ outside r H S, f x) + q.price b S

def reserve := univ.inf' univ_nonempty (q.expense b r H f)

theorem reserve_le (S : Finset (Torus n)) :
    q.reserve b r H f ≤ q.expense b r H f S := inf'_le _ (mem_univ _)

theorem optimal : ∃ S, q.reserve b r H f = q.expense b r H f S := by
  obtain ⟨S,_,he⟩ := exists_mem_eq_inf' univ_nonempty (q.expense b r H f)
  exact ⟨S,he⟩

theorem upper : q.reserve b r H f ≤ ∑ x ∈ H, f x := by
  have hh : q.price b (∅ : Finset (Torus n)) ≤ 0 := by
    simpa using (q.bounds b (∅ : Finset (Torus n))).2
  simpa [expense,outside] using (q.reserve_le b r H f ∅).trans
    (add_le_add (le_refl _) hh)

theorem exposed (hf : ∀ x, 0 ≤ f x) {S : Finset (Torus n)}
    (he : q.reserve b r H f = q.expense b r H f S) {x : Torus n}
    (hx : x ∈ outside r H S) : f x ≤ 2*q.base := by
  have hs : outside r H (insert x S) ⊆ (outside r H S).erase x := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_outside.mp hy
    exact mem_erase.mpr ⟨fun h => hn _ (mem_insert_self _ _) (h.symm ▸ center r x),
      mem_outside.mpr ⟨hy,fun z hz => hn z (mem_insert_of_mem hz)⟩⟩
  have hp := q.union b {x} S
  rw [q.singleton, singleton_union] at hp
  have hb := q.reserve_le b r H f (insert x S)
  rw [he,expense,expense] at hb
  linarith only [hb,hp,sum_erase_add _ f hx,
    sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => hf y)]

/-- Nonnegative tests with at most a base unit per box give lower bounds
for the nonlinear reserve. -/
theorem dual {w : Torus n → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : ∀ x ∈ H, w x ≤ f x)
    (h : ∀ y, ∑ x ∈ H ∩ box r y, w x ≤ q.base) :
    ∑ x ∈ H, w x ≤ q.reserve b r H f := by
  obtain ⟨S,he⟩ := q.optimal b r H f
  rw [he,expense,← sum_sdiff (outside_subset (r := r) H S)]
  change (∑ x ∈ H \ outside r H S, w x) + ∑ x ∈ outside r H S, w x ≤ _
  rw [add_comm]
  refine add_le_add (sum_le_sum fun x hx => hf x (mem_outside.mp hx).1) ?_
  let D := H \ outside r H S
  calc
    _ ≤ ∑ x ∈ D, ∑ y ∈ S, if x ∈ box r y then w x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
      simp only [outside,mem_filter,hs,true_and,not_forall,not_not] at hn
      obtain ⟨y,hy,hxy⟩ := hn
      refine le_trans (b := if x ∈ box r y then w x else 0) (by simp [hxy]) ?_
      exact single_le_sum (f := fun z => if x ∈ box r z then w x else 0)
        (fun _ _ => ite_nonneg (hw _) le_rfl) hy
    _ ≤ ∑ _ ∈ S, q.base := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => le_trans ?_ (h y)
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
      intro x hx
      exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    _ ≤ q.price b S := by simpa [mul_comm] using (q.bounds b S).1


variable [NeZero b] {s l : ℕ}

def refund (l : ℕ) (Z : Finset (Fine b n)) (Y : Finset (Torus n)) :=
  (q.base-p.base)*Y.card + (q.base-q.unit)*((Z.card:ℝ)-Y.card) +
    (q.unit/2)*(crowded l Z).card

omit [∀ i, NeZero (n i)] [NeZero b] in
theorem refund_lower (hp : p.Follows q) {a : Fine b n}
    {Z : Finset (Fine b n)} {Y : Finset (Torus n)} (hy : Y ⊆ Z.image (cell a)) (l : ℕ) :
    (q.unit/2)*(crowded l Z).card ≤ q.refund p b l Z Y := by
  have hc : (Y.card:ℝ) ≤ Z.card := by exact_mod_cast (card_le_card hy).trans card_image_le
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hp.base) (Nat.cast_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (by linarith only [q.unit_nonneg,q.small])) (sub_nonneg.mpr hc)))

/-- Transfer a local estimate on small inputs only. The new family is
selected from projected old centers. The two omitted energies and the
packing saving are retained separately. -/
theorem transfer (hp : p.Follows q) (hl : 2*l ≤ b^q.h)
    (hs : r+s ≤ b*(r-1)) (hr : 1 ≤ r)
    (a : Fine b n) (anchor : Torus n → Fine b n) (ha : ∀ x, cell a (anchor x) = x)
    {P : Finset (Fine b n)} {u : Fine b n → ℝ} (hu : ∀ y, 0 ≤ u y)
    (hin : ∀ x ∈ H, box s (anchor x) ⊆ P)
    (L : Finset (Fine b n) → Finset (Torus n) → ℝ) (N : ℝ)
    (h : ∀ A ⊆ P, ∀ B ⊆ H, (∀ x ∈ B, box s (anchor x) ⊆ A) →
      (∀ y ∈ A, u y ≤ 2*q.base) →
      (∑ x ∈ B, f x) + L A B ≤ (∑ y ∈ A, u y) + N)
    {Z : Finset (Fine b n)} (hz : q.reserve b r P u = q.expense b r P u Z) :
    ∃ Y ⊆ Z.image (cell a), Apart 1 Y ∧
      (∀ x ∈ outside r H Y, box s (anchor x) ⊆ outside r P Z) ∧
      p.reserve b r H f + L (outside r P Z) (outside r H Y) + q.refund p b l Z Y ≤
        q.reserve b r P u + N := by
  obtain ⟨Y,hy,hw,hy'⟩ := maximal_net 1 (Z.image (cell a))
  have hi := project_outside a anchor ha hs hr hin hy'
  refine ⟨Y,hy,hw,hi,?_⟩
  have hh := h _ (outside_subset P Z) _ (outside_subset H Y) hi
    (fun y he => q.exposed b r P u hu hz he)
  have he := p.reserve_le b r H f Y
  rw [hz,expense]
  rw [expense] at he
  unfold refund
  linarith only [he,hh,q.merge hy hw hl,q.decrease p hp b Y]

end Packing.Budget
end Mettapedia.Combinatorics.PolymerGas.CoverBox
