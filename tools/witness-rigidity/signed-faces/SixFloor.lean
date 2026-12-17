import WidthBudget

/-!
# The shift is a sum of three signs

Full words cancel by pairwise orthogonality. Lower words occur in
antipodal pairs. Each pair of triples cancels and each pair of
doubles contributes one sign.
-/

namespace SignedFaces.Six

open Finset Incidence

variable {S : Row} {a : Z → ℚ} {c : ℚ} {z : Z} {i : I}

theorem signs (u : Letter) (e : u ≠ 1) : slope u = 1 ∨ slope u = -1 := by
  fin_cases u <;> first | contradiction | norm_num [slope]

theorem coeff_zero (a : Z → ℚ) (i : I) (z : Z) :
    coeff a i 1 z = a z * slope (z i) := by norm_num [coeff,slope]

theorem Small.cancel_top (h : Small S a c) : ∑ z ∈ cube S, a z = 0 := by
  obtain ⟨j,ne,q,f⟩ := (h.mates 0).factor
  obtain ⟨k,ki,kj⟩ := third 0 j
  have g := (h.at_zero k).ortho rfl 0 j ki.symm kj.symm ne.symm
  rw [top_neutral] at f g
  calc
    _ = ∑ z ∈ cube S, q * (slope (z 0) * slope (z j)) := by
      apply sum_congr rfl
      intro z hz
      have e := f z hz
      rw [coeff_zero] at e
      rcases signs (z 0) ((mem_filter.mp hz).2 0) with p|p <;>
        simp only [p, one_mul, neg_mul, mul_one, mul_neg] at e ⊢ <;>
        first | exact e | exact neg_eq_iff_eq_neg.mp e
    _ = 0 := by rw [← mul_sum, g, mul_zero]

/-- Recover the omitted site in the support sets of two surviving words. -/
theorem restored {x y : Z} (hx : x i ≠ 1) (hy : y i ≠ 1) :
    off i x = off i y ↔ support x = support y := by
  refine ⟨fun e => ?_,fun e => congrArg (fun s : Finset I => s.erase i) e⟩
  have u := congrArg (insert i) e
  simpa only [off,insert_erase ((mem_support x i).mpr hx),
    insert_erase ((mem_support y i).mpr hy)] using u

theorem Small.companion (h : Small S a c) (hz : z ∈ S) (d : wt z = 2 ∨ wt z = 3)
    (hi : i ∈ support z) :
    ∃ y ∈ S, y ≠ z ∧ support y = support z ∧
      (∀ x ∈ S, support x = support z → x = y ∨ x = z) ∧
      (∀ j ∈ off i z, slope (y j) = -slope (z j)) ∧
      (wt z = 2 → coeff a i 1 z - coeff a i 1 y = 1 ∨ coeff a i 1 z - coeff a i 1 y = -1) ∧
      (wt z = 3 → coeff a i 1 z = coeff a i 1 y) := by
  have nz := (mem_support z i).mp hi
  have count := wt_off nz
  obtain ⟨y,hy,ne,e,u,b,p,t⟩ := (h.mates i).mate z (mem_filter.mpr ⟨hz,nz⟩) (by omega)
  obtain ⟨m,ny⟩ := mem_filter.mp hy
  refine ⟨y,m,ne,(restored ny nz).mp e,?_,b,fun w => p (by omega),fun w => t (by omega)⟩
  intro x mx ex
  have nx := (mem_support x i).mp (by rw [ex]; exact hi)
  exact u x (mem_filter.mpr ⟨mx,nx⟩) ((restored nx nz).mpr ex)

/-- Using a second projection is essential. The first one does not see
the sign of the deleted column. -/
theorem Small.antipodes (h : Small S a c) (hz : z ∈ S) (d : wt z = 2 ∨ wt z = 3) :
    ∃ y ∈ S, y ≠ z ∧ support y = support z ∧
      (∀ x ∈ S, support x = support z → x = y ∨ x = z) ∧
      (wt z = 2 → a z + a y = 1 ∨ a z + a y = -1) ∧
      (wt z = 3 → a z + a y = 0) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support z).card from
    show 0 < wt z by omega)
  obtain ⟨y,hy,ne,e,u,_,p,t⟩ := h.companion hz d hi
  have nz := (mem_support z i).mp hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (off i z).card by have := wt_off nz; omega)
  obtain ⟨dif,mj⟩ := mem_erase.mp hj
  obtain ⟨v,hv,dv,ev,_,b,_,_⟩ := h.companion hz d mj
  have eq := (u v hv ev).resolve_right dv
  subst v
  have r := b i (mem_erase.mpr ⟨dif.symm,hi⟩)
  refine ⟨y,hy,ne,e,u,?_⟩
  simp only [coeff_zero,r,mul_neg,sub_neg_eq_add,← add_mul] at p t
  rcases signs (z i) nz with f|f
  · simp only [f, mul_one] at p t
    exact ⟨p,fun w => by rw [← sub_neg_eq_add]; exact sub_eq_zero.mpr (t w)⟩
  · simp only [f, mul_one, mul_neg,neg_neg] at p t
    constructor
    · intro w
      rcases p w with l|l
      · exact .inr (neg_eq_iff_eq_neg.mp l)
      · exact .inl (neg_injective l)
    · intro w
      rw [← sub_neg_eq_add]
      exact sub_eq_zero.mpr (neg_eq_iff_eq_neg.mp (t w))

/-- Induction on complete fibres of the support map. -/
theorem sum_pairs {P : ℚ → Prop} {B : ℕ → ℚ → Prop} (start : B 0 0)
    (step : ∀ n x y, B n x → P y → B (n+1) (x+y)) (n : ℕ) (T : Row)
    (size : T.card = 2*n)
    (pairs : ∀ z ∈ T, ∃ y ∈ T, y ≠ z ∧ support y = support z ∧
      (∀ w ∈ T, support w = support z → w = y ∨ w = z) ∧ P (a z + a y)) :
    B n (∑ z ∈ T, a z) := by
  induction n generalizing T with
  | zero =>
    have : T = ∅ := card_eq_zero.mp (by omega)
    rw [this,sum_empty]
    exact start
  | succ n ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨y,hy,ne,e,u,p⟩ := pairs z hz
    have my : y ∈ T.erase z := mem_erase.mpr ⟨ne,hy⟩
    let V := (T.erase z).erase y
    have mem (w : Z) : w ∈ V ↔ w ∈ T ∧ support w ≠ support z := by
      constructor
      · intro wv
        obtain ⟨dy,rv⟩ := mem_erase.mp wv
        obtain ⟨dz,mt⟩ := mem_erase.mp rv
        exact ⟨mt,fun q => (u w mt q).elim dy dz⟩
      rintro ⟨m,d⟩
      exact mem_erase.mpr ⟨by rintro rfl; exact d e,
        mem_erase.mpr ⟨by rintro rfl; exact d rfl,m⟩⟩
    have l : V.card = 2*n := by
      have := card_erase_add_one my
      have := card_erase_add_one hz
      unfold V
      omega
    have prev : B n (∑ x ∈ V, a x) := by
      apply ih V l
      intro x xv
      obtain ⟨m,d⟩ := (mem x).mp xv
      obtain ⟨v,mv,dv,ev,q,r⟩ := pairs x m
      exact ⟨v,(mem v).mpr ⟨mv,ev ▸ d⟩,dv,ev,fun w h => q w ((mem w).mp h).1,r⟩
    rw [← sum_erase_add T a hz, ← sum_erase_add _ a my, add_assoc, add_comm (a y)]
    exact step n _ _ prev p

theorem Small.cancel_triples (h : Small S a c) : ∑ z ∈ layer S 3, a z = 0 := by
  apply sum_pairs (P := fun x => x = 0) (B := fun _ x => x = 0) rfl
    (by intro n x y f g; rw [f,g,add_zero]) 4 _ h.triples
  intro z hz
  obtain ⟨m,d⟩ := mem_filter.mp hz
  obtain ⟨y,hy,ne,e,u,_,t⟩ := h.antipodes m (.inr d)
  have w : wt y = wt z := congrArg Finset.card e
  exact ⟨y,mem_filter.mpr ⟨hy,w.trans d⟩,ne,e,fun x r => u x (mem_filter.mp r).1,t d⟩

theorem Small.three_signs (h : Small S a c) : ¬allowed (∑ z ∈ layer S 2, a z) := by
  let B (n : ℕ) (x : ℚ) := ∃ k : ℕ, k ≤ n ∧ x = 2 * (k : ℚ) - n
  let P (x : ℚ) := x = 1 ∨ x = -1
  have step (n : ℕ) (x y : ℚ) (u : B n x) (v : P y) : B (n+1) (x+y) := by
    obtain ⟨k,l,rfl⟩ := u
    rcases v with rfl|rfl
    · exact ⟨k+1,by omega,by push_cast; ring⟩
    · exact ⟨k,by omega,by push_cast; ring⟩
  have bound : B 3 (∑ z ∈ layer S 2, a z) := by
    apply sum_pairs (P := P) (B := B) ⟨0,le_rfl,by norm_num⟩ step 3 _ h.doubles
    intro z hz
    obtain ⟨m,d⟩ := mem_filter.mp hz
    obtain ⟨y,hy,ne,e,u,p,_⟩ := h.antipodes m (.inl d)
    have w : wt y = wt z := congrArg Finset.card e
    exact ⟨y,mem_filter.mpr ⟨hy,w.trans d⟩,ne,e,fun x r => u x (mem_filter.mp r).1,p d⟩
  obtain ⟨k,l,r⟩ := bound
  rw [r]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;>
    norm_num [allowed]

theorem Small.forbidden (h : Small S a c) (ex : expansion S a c) : ¬allowed c := by
  have e := ex fun _ => 0
  have zero : ∑ z ∈ S, a z = c := by simpa [face] using e
  rw [← h.sum_layers a, h.cancel_top, h.cancel_triples, zero_add, zero_add] at zero
  rw [← zero]
  exact h.three_signs

/-- Only the five-site lower bound and minimum patterns are assumed.
No six-site catalogue or information on larger five-site sets is used. -/
theorem floor_of_five (p : Five) (hc : allowed c) (hs : Span S c) : 23 ≤ S.card := by
  obtain ⟨b,hb⟩ := hs
  have laws (i : I) (u : Letter) := p _ _ _ _ (shift hc u) (contract (a := b) hb i u)
  by_contra e
  have h : Small S b c := ⟨by omega,fun i u => (laws i u).1,fun i u => (laws i u).2⟩
  exact h.forbidden hb hc

#print axioms floor_of_five

end SignedFaces.Six
