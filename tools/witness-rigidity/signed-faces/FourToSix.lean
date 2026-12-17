import ZeroPairs

/-!
# Four-site regularity implies the six-site floor

Equality in the first moment at a singleton site determines all eight
full coefficients. Their only possible values are ±1/8.
-/

namespace SignedFaces.Five

open Finset Incidence

variable {S : R} {a : V → ℚ} {i : D} {z : V}

theorem sq (u : Letter) (d : u ≠ 1) : Incidence.slope u * Incidence.slope u = 1 := by
  rcases Six.signs u d with e|e <;> rw [e] <;> norm_num

theorem signs_prod (f : dense z) :
    (∏ j, Incidence.slope (z j)) * ∏ j, Incidence.slope (z j) = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ => sq _ (f j)

theorem signed {x : ℚ} (e : x*x = 1) : x = 1 ∨ x = -1 := by
  have t : (x-1)*(x+1) = 0 := by linarith
  rcases mul_eq_zero.mp t with p|p
  · exact .inl (by linarith)
  exact .inr (by linarith)

theorem peak {T : R} {f : V → ℚ} (n : T.card = 8)
    (b : ∀ z ∈ T, f z = 1 ∨ f z = -1) (p : (∑ z ∈ T, f z) = 8 ∨ (∑ z ∈ T, f z) = -8) :
    ∃ r : ℚ, ∀ z ∈ T, f z = r := by
  rcases p with p|p
  · have l : ∀ z ∈ T, f z ≤ (1 : ℚ) := by
      intro z m
      rcases b z m with d|d <;> rw [d]
      norm_num
    exact ⟨1,(sum_eq_sum_iff_of_le l).mp (by simp [p,n])⟩
  have l : ∀ z ∈ T, (-1 : ℚ) ≤ f z := by
    intro z m
    rcases b z m with d|d <;> rw [d]
    norm_num
  have t := (sum_eq_sum_iff_of_le l).mp (by simp [p,n])
  exact ⟨-1,fun z hz => (t z hz).symm⟩

variable (h : Center S a)
include h

theorem Center.moment (i : D) : ∑ z ∈ S, a z * Incidence.slope (z i) = 0 := by
  let X (k : D) : ℚ := if k = i then 1 else 0
  have f (z : V) : face z X = 1 + Incidence.slope (z i) := by
    unfold face
    rw [prod_eq_single i]
    · simp [X]
    · intro k _ n
      simp [X,n]
    simp
  obtain ⟨k,d⟩ := exists_ne i
  have x : ∏ j, X j = 0 := prod_eq_zero (mem_univ k) (by simp [X,d])
  have z : ∑ w ∈ S, a w = 0 := by simpa [face] using h.expr fun _ => 0
  have p := h.expr X
  simp_rw [f, mul_add, mul_one] at p
  rw [sum_add_distrib,z,x,zero_add,zero_add] at p
  exact p

theorem Center.split (f : V → ℚ) (none : noConst S) :
    (∑ z ∈ top S, f z) + (∑ z ∈ doubles S, f z) + ∑ z ∈ singles S, f z = ∑ z ∈ S, f z := by
  rw [top,doubles,singles,sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  rcases h.shape hz with w|w
  · simp [w,(all_sites _).mpr w]
  have n := none _ hz
  have v : ¬dense z := by rw [← all_sites]; omega
  rcases show wt z = 2 ∨ wt z = 1 by omega with q|q <;> simp [q,v]

theorem Center.large (none : noConst S) :
    ∃ j, (∑ z ∈ top S, a z * Incidence.slope (z j)) = 1 ∨
      (∑ z ∈ top S, a z * Incidence.slope (z j)) = -1 := by
  obtain ⟨z,y,ne,q⟩ := card_eq_two.mp (h.two none)
  have hz : z ∈ singles S := by rw [q]; simp
  have hy : y ∈ singles S := by rw [q]; simp
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (supp z).card by rw [one_card hz]; decide)
  have d := h.difference none hz hy ne.symm
  have sign := h.opposite (low_one hz) (low_one hy) ne.symm (h.same hz hy) j mj
  have two : ∑ x ∈ doubles S, a x * Incidence.slope (x j) = 0 := by
    apply sum_eq_zero
    intro x hx
    have e : x j = 1 := by
      by_contra v
      exact disjoint_left.mp (h.free hz hx) mj ((mem_supp x j).mpr v)
    simp [e,Incidence.slope]
  have p := h.moment j
  rw [← h.split _ none,two,q,sum_insert (by simpa using ne : z ∉ ({y} : R)),
    sum_singleton,sign] at p
  refine ⟨j,?_⟩
  rcases Six.signs (z j) ((mem_supp z _).mp mj) with e|e <;>
    rw [e] at p <;> rcases d with d|d <;> first | left; linarith | right; linarith

theorem Center.factor (none : noConst S) :
    ∃ j, ∃ q : ℚ, ∀ z ∈ top S, a z = q * Incidence.slope (z j) := by
  obtain ⟨j,w⟩ := h.large none
  let f (z : V) := 8 * (a z * Incidence.slope (z j))
  have b : ∀ z ∈ top S, f z = 1 ∨ f z = -1 := by
    intro z hz
    have d := (mem_filter.mp hz).2
    have p := h.score8 h.regular hz
    unfold score at p
    have t : a z * 8 = ∏ k, Incidence.slope (z k) := by
      have q := congrArg (fun r : ℚ => r * ∏ k, Incidence.slope (z k)) p
      calc
        _ = a z * 8 * ((∏ k, Incidence.slope (z k)) * ∏ k, Incidence.slope (z k)) := by
          rw [signs_prod d,mul_one]
        _ = _ := by rw [one_mul] at q; exact Eq.trans (by ring) q
    have g : f z = (∏ k, Incidence.slope (z k)) * Incidence.slope (z j) := by
      rw [← t]
      unfold f
      ring
    rw [g]
    apply signed
    rw [mul_mul_mul_comm,signs_prod d,sq _ (d j),one_mul]
  have m : (∑ z ∈ top S, f z) = 8 ∨ (∑ z ∈ top S, f z) = -8 := by
    unfold f
    rw [← mul_sum]
    rcases w with w|w <;> rw [w] <;> norm_num
  obtain ⟨r,p⟩ := peak (h.eight h.regular) b m
  refine ⟨j,r/8,fun z hz => ?_⟩
  rw [← p z hz]
  unfold f
  calc
    _ = a z * (Incidence.slope (z j) * Incidence.slope (z j)) := by
      rw [sq _ ((mem_filter.mp hz).2 j),mul_one]
    _ = _ := by ring

theorem Center.close (none : noConst S) (hz : z ∈ S) (d : wt z = 1 ∨ wt z = 2) :
    ∃ y ∈ S, y ≠ z ∧ supp y = supp z ∧ (∀ x ∈ S, supp x = supp z → x = y ∨ x = z) ∧
      (∀ j ∈ supp z, Incidence.slope (y j) = -Incidence.slope (z j)) ∧
      (wt z = 1 → a z - a y = 1 ∨ a z - a y = -1) ∧ (wt z = 2 → a z = a y) := by
  rcases d with d|d
  · have l : z ∈ singles S := mem_filter.mpr ⟨hz,d⟩
    obtain ⟨y,hy,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : R).card < (singles S).card by rw [h.two none,card_singleton]; decide)
    have ne := show y ≠ z by simpa using n
    have q := h.same l hy
    exact ⟨y,(mem_filter.mp hy).1,ne,q,
      h.unique (low_one l) (low_one hy) ne q (none _ hz),h.opposite (low_one l) (low_one hy) ne q,
      fun _ => h.difference none l hy ne,by omega⟩
  have l : z ∈ doubles S := mem_filter.mpr ⟨hz,d⟩
  obtain ⟨y,hy,n,q,t⟩ := h.equal none l
  exact ⟨y,(mem_filter.mp hy).1,n,q,
    h.unique (low_two l) (low_two hy) n q (none _ hz),h.opposite (low_two l) (low_two hy) n q,
    by omega,fun _ => t.symm⟩

omit h in
theorem zero (reg : Regular) (bal : Balanced) : Six.Zero := by
  intro T b n ex
  have g : Center T b :=
    ⟨⟨n,by unfold allowed; decide,fun X => (ex X).trans (add_zero _).symm⟩,reg,bal⟩
  exact ⟨g.orthogonal,fun _ m => g.shape m,g.four,
    fun none => ⟨fun _ m d => g.close none m d,g.factor none⟩⟩

omit h in
theorem floor_of_four (reg : Regular) (bal : Balanced) (c : ℚ) (T : Finset (Words 6))
    (hc : allowed c) (hs : Span T c) : 23 ≤ T.card :=
  Six.floor_of_minima (columns reg) (zero reg bal) c T hc hs

#print axioms floor_of_four

end SignedFaces.Five
