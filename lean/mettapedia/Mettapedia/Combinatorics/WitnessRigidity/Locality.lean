import Mettapedia.Combinatorics.WitnessRigidity.Sampling

/-!
# Locality of the coefficient queries

A selection depends only on the pivot and its single exchanges. After
this selection every entry of the requested derivative rows is either
known, zero by degree, or one of at most d−1 extra coefficients.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}
variable {a b : ι} {r : Option (ι × Finset ι)}
variable {L : Finset (Finset ι)}

def AgreeOn (f g : Finset ι → K) (L : Finset (Finset ι)) : Prop :=
  ∀ T ∈ L, face f T ∅ = face g T ∅

omit [DecidableEq K] in
theorem AgreeOn.pivot (h : AgreeOn f g (neighbourhood Y)) :
    face f Y ∅ = face g Y ∅ := h _ (mem_insert_self ..)

omit [DecidableEq K] in
theorem AgreeOn.exchange (h : AgreeOn f g (neighbourhood Y)) (ha : a ∈ Y)
    (hi : i ∉ Y) : entry f (Y.erase a) i = entry g (Y.erase a) i :=
  h _ (mem_insert_of_mem (mem_image.mpr
    ⟨(a,i),mem_product.mpr ⟨ha,mem_compl.mpr hi⟩,rfl⟩))

omit [DecidableEq K] in
theorem AgreeOn.crosses (h : AgreeOn f g (neighbourhood Y)) (hc : Crosses f Y i a b) :
    Crosses g Y i a b := by
  obtain ⟨hi,ha,hb,hne,hc⟩ := hc
  exact ⟨hi,ha,hb,hne,by rwa [← h.exchange ha hi, ← h.exchange hb hi]⟩

omit [DecidableEq K] in
theorem AgreeOn.selection (h : AgreeOn f g (neighbourhood Y)) (hr : Selects f Y r) :
    Selects g Y r := by
  rcases r with _|⟨i,T⟩
  · have hs : AgreeOn g f (neighbourhood Y) := fun _ hT => (h _ hT).symm
    exact fun i a b hc => hr i a b (hs.crosses hc)
  · obtain ⟨a,b,hc,he⟩ := hr
    exact ⟨a,b,h.crosses hc,he⟩

omit [DecidableEq K] in
theorem AgreeOn.basic (h : AgreeOn f g (neighbourhood Y)) (p : Pivot f Y) (q : Pivot g Y)
    (ha : a ∈ Y) (i : ι) : entry f (Y.erase a) i = entry g (Y.erase a) i := by
  by_cases hi : i ∈ Y
  · by_cases he : i = a
    · subst i
      rw [entry,entry,insert_erase ha,h.pivot]
    · have h₀ := mem_erase.mpr ⟨he,hi⟩
      rw [entry_of_mem p.lower (card_erase_lt_of_mem ha) h₀,
        entry_of_mem q.lower (card_erase_lt_of_mem ha) h₀]
  · exact h.exchange ha hi

omit [DecidableEq K] in
theorem AgreeOn.rows (h : AgreeOn f g (neighbourhood Y)) (p : Pivot f Y) (q : Pivot g Y)
    (hr : Selects f Y r) (ht : AgreeOn f g (extraLayer Y r))
    (hs : S ∈ selectedRows Y r) (j : ι) :
    entry f S j = entry g S j := by
  have habase (hS : S ∈ basicRows Y) : entry f S j = entry g S j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    exact h.basic p q ha j
  rcases r with _|⟨i,T⟩
  · exact habase hs
  · rcases mem_insert.mp hs with rfl|hs
    · obtain ⟨a,b,hc,rfl⟩ := hr
      have hl := hc.size
      obtain ⟨hi,ha,hb,hne,_⟩ := hc
      by_cases hj : j ∈ probe Y i a b
      · rw [entry_of_mem p.lower (by omega) hj,entry_of_mem q.lower (by omega) hj]
      by_cases hjY : j ∈ Y
      · have : j = a ∨ j = b := by
          by_contra! hne'
          exact hj (mem_insert_of_mem (mem_erase.mpr
            ⟨hne'.2,mem_erase.mpr ⟨hne'.1,hjY⟩⟩))
        rcases this with rfl|rfl
        · rw [entry,entry,probe,insert_comm,erase_right_comm,
            insert_erase (mem_erase.mpr ⟨hne,ha⟩)]
          exact h.exchange hb hi
        · rw [entry,entry,probe,insert_comm,insert_erase (mem_erase.mpr ⟨Ne.symm hne,hb⟩)]
          exact h.exchange ha hi
      · have hj' : j ≠ i := fun e => hj (e.symm ▸ mem_insert_self ..)
        exact ht _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj',mem_compl.mpr hjY⟩,rfl⟩)
    · exact habase hs

omit [DecidableEq K] in
theorem AgreeOn.gradients (h : AgreeOn f g (neighbourhood Y)) (p : Pivot f Y)
    (q : Pivot g Y) : gradient f Y = gradient g Y := by
  funext i a
  by_cases ha : a ∈ Y
  · rw [gradient,gradient,ite_eq_left ha,ite_eq_left ha,h.basic p q ha,h.pivot]
  · simp [gradient,ha]

omit [DecidableEq K] in
theorem AgreeOn.offsets (h : AgreeOn f g (neighbourhood Y)) (ht : AgreeOn f g (nextLayer Y)) :
    offset f Y = offset g Y := by
  funext i
  have he : entry f Y i = entry g Y i := by
    by_cases hi : i ∈ Y
    · rw [entry,entry,insert_eq_of_mem hi,h.pivot]
    · exact ht _ (mem_image_of_mem _ (mem_compl.mpr hi))
  rw [offset,offset,he,h.pivot]

omit [DecidableEq K] in
theorem AgreeOn.axis (h : AgreeOn f g (neighbourhood Y)) (p : Pivot f Y) (q : Pivot g Y)
    (hr : Selects f Y r) (ht : AgreeOn f g (extraLayer Y r)) :
    selectedAxis f Y r = selectedAxis g Y r := by
  rcases r with _|⟨i,T⟩
  · rfl
  · have he := funext (h.rows p q hr ht (show T ∈ selectedRows Y (some (i,T))
        from mem_insert_self ..))
    simp only [selectedAxis,response,he,h.gradients p q]

theorem AgreeOn.small (h : AgreeOn f g (neighbourhood Y)) (p : SmallPivot f Y)
    (hg : Vanishes g Y.card) (hs : 2 * weight g < 3 * 2^Y.card) : SmallPivot g Y :=
  ⟨⟨hg, h.pivot ▸ p.detects⟩, hs⟩

theorem Selects.determines (hr : Selects f Y r) (p : SmallPivot f Y)
    (hg : Vanishes g Y.card) (hs : 2 * weight g < 3 * 2^Y.card)
    (h : AgreeOn f g (neighbourhood Y)) (ht : AgreeOn f g (extraLayer Y r))
    (hu : AgreeOn f g (nextLayer Y)) : f = g := by
  have q := h.small p hg hs
  have e := p.toPivot.reconstruct (hr.reads p)
  rw [h.pivot,h.offsets hu,h.gradients p.toPivot q.toPivot,h.axis p.toPivot q.toPivot hr ht] at e
  exact e.trans (q.toPivot.reconstruct ((h.selection hr).reads q)).symm

theorem Selects.determines_seed {f g : Finset ι → F} (hr : Selects (twist f) Y r)
    (p : SmallPivot (twist f) Y) (hg : Vanishes (twist g) Y.card)
    (hs : 2 * weight (twist g) < 3 * 2^Y.card)
    (h : AgreeOn (twist f) (twist g) (neighbourhood Y))
    (ht : AgreeOn (twist f) (twist g) (extraLayer Y r))
    (hf : Indicator f) (hg' : Indicator g) (hz : f z ≠ 0) (hz' : g z ≠ 0) : f = g := by
  have q := h.small p hg hs
  have c := hr.sufficient p
  have e := (h.selection hr).sufficient q
  have hk (b) : rowKernel (twist f) (selectedRows Y r) b ↔
      rowKernel (twist g) (selectedRows Y r) b := by
    unfold rowKernel
    refine forall_congr' fun S => forall_congr' fun hS => ?_
    rw [funext (h.rows p.toPivot q.toPivot hr ht hS)]
  funext x
  have hv : f x ≠ 0 ↔ g x ≠ 0 := by
    simp only [c.seed p hf hz x, e.seed q hg' hz' x,hk]
  by_cases hx : f x ≠ 0
  · exact ((hf _).resolve_left hx).trans ((hg' _).resolve_left (hv.mp hx)).symm
  · rw [not_not.mp hx, not_not.mp (mt hv.mpr hx)]

end Mettapedia.Combinatorics.WitnessRigidity
