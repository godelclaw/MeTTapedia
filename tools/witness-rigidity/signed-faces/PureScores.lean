import SmallThreshold

/-!
# Scores in pure contractions

A family containing only constant and full rows has one possible
nonzero score on the full rows as long as one corner is absent.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {α : Type*} {n m : ℕ} {S : Finset (Words n)} {c : ℚ} {a : Words n → ℚ}

theorem essential (lo : Six.Bound n m) (hc : allowed c) (ex : IdentityAt S a c)
    (e : S.card = m) (z : Words n) (hz : z ∈ S) : a z ≠ 0 := by
  intro q
  have b : Span (S.erase z) c := by
    refine ⟨a,fun X => ?_⟩
    rw [sum_erase_eq_sub hz,q,zero_mul,sub_zero,ex X]
  have := lo _ _ hc b
  have := card_erase_add_one hz
  omega

theorem pure_of_uniform (h : Six.Uniform n m) (hc : allowed c) (hs : Span S c)
    (e : S.card = m) (z : Words n) (hz : z ∈ S) : dense z ∨ unit z := by
  by_cases p : dense z
  · exact .inl p
  right
  intro j
  by_contra v
  exact p fun k d => v ((h _ _ hc hs e z hz k j).mp d)

theorem val_score {z : Words n} (f : dense z) (x : Point n) (b : ℚ)
    (p : 0 ≤ b * parityOf z) : 0 ≤ parity x * (b * value z x) := by
  rw [val_dense f]
  by_cases e : z = corner x
  · subst z
    have q : parityOf (corner x) = parity x := prod_congr rfl fun j _ => corner_sign x j
    rw [q,mul_comm] at p
    simp only [↓reduceIte,← mul_assoc]
    exact mul_nonneg p (by positivity)
  simp [e]

def Exact (T : Finset α) (w : α → Words n) (b : α → ℚ) (c : ℚ) :=
  ∀ x, eval T w b x = parity x + c

theorem pure_score {T : Finset α} {w : α → Words n} {b : α → ℚ}
    (h : Exact T w b c) (pure : ∀ t ∈ T, dense (w t) ∨ unit (w t))
    (small : (T.filter fun s => dense (w s)).card < 2^n)
    {t : α} (one : ∀ s ∈ T, w s = w t → s = t) (mt : t ∈ T) (f : dense (w t)) (ne : b t ≠ 0) :
    b t * parityOf (w t) * 2^n = 2 := by
  classical
  have size : ((T.filter fun s => dense (w s)).image (readAt ∘ w)).card < (univ : Finset (Point n)).card :=
    card_image_le.trans_lt (by simpa [Point] using small)
  obtain ⟨y,_,miss⟩ := exists_mem_notMem_of_card_lt_card size
  have no (s : α) (m : s ∈ T) : w s ≠ corner y := by
    intro e
    exact miss (mem_image.mpr ⟨s,mem_filter.mpr ⟨m,by rw [e]; exact corner_dense _⟩,
      by simp [e,read_corner]⟩)
  let x := readAt (w t)
  have ex : w t = corner x := (corner_read f).symm
  have q : b t * 2^n = parity x - parity y := by
    have r := congrArg₂ (· - ·) (h x) (h y)
    rw [eval,eval,← sum_sub_distrib,add_sub_add_right_eq_sub,
      sum_eq_single_of_mem t mt] at r
    · have h₁ : value (w t) x = 2^n := by rw [val_dense f]; simp [ex]
      have h₂ : value (w t) y = 0 := by rw [val_dense f]; simp [no t mt]
      simpa only [h₁,h₂,mul_zero,sub_zero] using r
    intro s m d
    rcases pure s m with g|g
    · have h' : w s ≠ corner x := fun v => d (one s m (v.trans ex.symm))
      simp [val_dense g,h',no s m]
    simp [val_unit g]
  have v : (2 : ℚ)^n ≠ 0 := by positivity
  have l := mul_ne_zero ne v
  have e : parity x = parityOf (w t) := parity_read f
  rw [← e,mul_right_comm]
  rcases parity_cases x with a|a <;> rcases parity_cases y with d|d <;>
    rw [a,d] at q <;> rw [q,a] <;> norm_num at q ⊢ <;> contradiction

theorem IdentityAt.exact (h : IdentityAt S a c) : Exact S id a c :=
  fun x => h (sign ∘ x)

theorem diff_slope (v u : Letter) (d : v ≠ u) : Incidence.slope v - Incidence.slope u ≠ 0 := by
  fin_cases v <;> fin_cases u <;> first | contradiction | norm_num [Incidence.slope]

variable {U : Finset (Words (n+1))} {b : Words (n+1) → ℚ} {i : Fin (n+1)} {u : Letter}

abbrev weight (b : Words (n+1) → ℚ) (i : Fin (n+1)) (u : Letter) (z : Words (n+1)) :=
  b z * (Incidence.slope (z i) - Incidence.slope u)

theorem contract (h : IdentityAt U b c) (i : Fin (n+1)) (u : Letter) :
    Exact (keep U i u) (eraseSite i) (weight b i u) (-Incidence.slope u * c) := by
  intro x
  have p := IdentityAt.exact h (plug i true x)
  have q := IdentityAt.exact h (plug i false x)
  rw [parity_plug] at p q
  let r := Incidence.slope u
  calc
    _ = ((1 - r)/2) * eval U id b (plug i true x) -
        ((1 + r)/2) * eval U id b (plug i false x) := by
      rw [eval,eval,eval,keep,sum_filter,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      rw [val_plug,val_plug]
      by_cases d : z i = u <;>
        simp [d,weight,r,sign] <;> ring
    _ = _ := by rw [p,q]; unfold r; norm_num [sign]; ring

theorem tight_score (lo : Six.Bound n m) (un : Six.Uniform n m) (s : m < 2^n)
    (hc : allowed c) (ex : IdentityAt U b c) (l : (keep U i u).card = m)
    {z : Words (n+1)} (hz : z ∈ keep U i u) (ne : b z ≠ 0) (f : dense (eraseSite i z)) :
    weight b i u z * parityOf (eraseSite i z) * 2^n = 2 := by
  have span := contraction (S := U) (c := c) ⟨b,ex⟩ i u
  have g : (drop U i u).card = m :=
    le_antisymm (card_image_le.trans l.le) (lo _ _ (shift hc u) span)
  exact pure_score (contract ex i u) (fun _ q =>
    pure_of_uniform un (shift hc u) span g _ (mem_image_of_mem _ q))
    ((card_filter_le _ _).trans_lt (l.trans_lt s))
    (fun _ q => distinct (by rw [l,g]) q hz) hz f
    (mul_ne_zero ne (diff_slope _ _ (mem_filter.mp hz).2))

end SignedFaces.Cube
