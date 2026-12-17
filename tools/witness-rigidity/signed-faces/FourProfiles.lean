import DistinctFive

/-!
# Four-site hypotheses for the five-site equality cases

The two premises concern nine distinct words. Regularity of full
coefficients controls each optimal contraction, including its sign.
-/

namespace SignedFaces.Five

open Finset Incidence

abbrev D := Fin 5
abbrev V := Words 5
abbrev R := Finset V
abbrev J := Fin 4
abbrev W := Words 4
abbrev dense {n} (x : Words n) := ∀ j, x j ≠ 1
abbrev supp {n} (x : Words n) := univ.filter fun j => x j ≠ 1
def top {n} (S : Finset (Words n)) := S.filter dense
def lower {n} (S : Finset (Words n)) := S.filter fun z => ¬dense z
def score {n} (b : Words n → ℚ) (z : Words n) :=
  b z * ∏ j, Incidence.slope (z j)
def IdentityAt {n} (S : Finset (Words n)) (b : Words n → ℚ) (c : ℚ) :=
  ∀ X : Fin n → ℚ, (∑ z ∈ S, b z * face z X) = (∏ j, X j) + c

structure Header (T : Finset W) (b : W → ℚ) : Prop where
  size : (top T).card = 4 ∨ (top T).card = 8
  main : ∀ z ∈ top T, score b z * (top T).card = 1
  clash : (top T).card = 4 → ∀ i, ∃ j, j ≠ i ∧
    ∀ u : Letter, u ≠ 1 → ∃ z ∈ lower T, z j = u
  rest : (top T).card = 8 → ∀ z ∈ lower T, wt z = 0

def doubles {n} (T : Finset (Words n)) := T.filter fun z => wt z = 2
def singles {n} (T : Finset (Words n)) := T.filter fun z => wt z = 1

structure AtZero (T : Finset W) (b : W → ℚ) : Prop where
  half : ∀ j, ∑ z ∈ top T, Incidence.slope (z j) = 0
  gap : ∀ z ∈ T, wt z ≠ 3
  two : 2 ≤ (doubles T).card
  mates : ∀ z ∈ doubles T, ∃ y ∈ T, y ≠ z ∧ supp y = supp z ∧
    ((∀ w ∈ T, wt w ≠ 0) → b y = b z)
  difference : (∀ z ∈ T, wt z ≠ 0) → ∀ z ∈ singles T, ∀ y ∈ singles T,
    y ≠ z → supp y = supp z → b z - b y = 1 ∨ b z - b y = -1

def Regular : Prop := ∀ (T : Finset W) (b : W → ℚ) (c : ℚ),
  allowed c → T.card = 9 → IdentityAt T b c → Header T b

def Balanced : Prop := ∀ (T : Finset W) (b : W → ℚ),
  T.card = 9 → IdentityAt T b 0 → (top T).card = 4 → AtZero T b

abbrev del (i : D) (z : V) : W := eraseSite i z
abbrev trim (S : R) (i : D) (u : Letter) := drop S i u
abbrev openAt (i : D) (z : V) := ∀ j, j ≠ i → z j ≠ 1
abbrev cut (T : R) (i : D) := T.filter (openAt i)
abbrev cnt (S : R) (i : D) (u : Letter) := (cut (keep S i u) i).card
abbrev wgt (a : V → ℚ) (i : D) (u : Letter) (z : V) :=
  a z * (Incidence.slope (z i) - Incidence.slope u)
abbrev Tight (S : R) (i : D) (u : Letter) := (keep S i u).card = 9
abbrev fibre (S : R) (i : D) (u : Letter) := S.filter fun z => z i = u

variable {S : R} {a : V → ℚ} {c : ℚ} {i : D} {u : Letter} {z : V}

theorem mem_supp {n} (w : Words n) (j : Fin n) : j ∈ supp w ↔ w j ≠ 1 := by simp

theorem dense_del (i : D) (z : V) : dense (del i z) ↔ openAt i z := by
  refine ⟨fun h j ne => ?_,fun h k => h _ (i.succAbove_ne k)⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact h k

theorem supp_del (i : D) (z : V) :
    (supp (del i z)).image i.succAbove = (supp z).erase i := by
  ext j
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨i.succAbove_ne k,(mem_supp _ _).mpr (mem_filter.mp hk).2⟩
  intro h
  obtain ⟨d,m⟩ := mem_erase.mp h
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq d
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(mem_supp z _).mp m⟩,rfl⟩

theorem del_size (i : D) (z : V) :
    wt z = wt (del i z) + (if z i = 1 then 0 else 1) := by
  have q : wt (del i z) = ((supp z).erase i).card := by
    rw [← supp_del,card_image_of_injective _ Fin.succAbove_right_injective]
    rfl
  rw [q]
  by_cases e : z i = 1
  · simp [e,wt]
  simp only [e,↓reduceIte]
  exact (card_erase_add_one ((mem_supp z i).mpr e)).symm

theorem all_sites {n} (z : Words n) : wt z = n ↔ dense z := by
  have l : Fintype.card (Fin n) = n := Fintype.card_fin n
  exact Iff.trans (show wt z = n ↔ supp z = univ by
    simpa only [l,wt,supp] using (card_eq_iff_eq_univ (supp z))) <|
    ⟨fun h j => (mem_supp z j).mp (by rw [h]; exact mem_univ _),
      fun h => eq_univ_of_forall fun j => (mem_supp z j).mpr (h j)⟩

theorem top_cut (T : R) (i : D) : top (T.image (del i)) = (cut T i).image (del i) := by
  rw [top, filter_image]
  congr 1
  exact filter_congr fun z _ => dense_del i z

theorem lower_cut (T : R) (i : D) :
    lower (T.image (del i)) = (T.filter fun z => ¬openAt i z).image (del i) := by
  rw [lower,filter_image]
  congr 1
  exact filter_congr fun z _ => (dense_del i z).not

structure MinSet (S : R) (a : V → ℚ) (c : ℚ) : Prop where
  size : S.card = 14
  legal : allowed c
  expr : IdentityAt S a c

variable (h : MinSet S a c)
include h

theorem MinSet.kept (i : D) (u : Letter) : 9 ≤ (keep S i u).card :=
  Six.four.kept h.legal ⟨a,h.expr⟩ i u

theorem MinSet.cap (i : D) (u : Letter) : (fibre S i u).card ≤ 5 := by
  have f : (fibre S i u).card + (keep S i u).card = S.card :=
    card_filter_add_card_filter_not (s := S) fun z => z i = u
  have := h.size
  have := h.kept i u
  omega

theorem MinSet.cover (i : D) (u : Letter) : ∃ v, Tight S i v ∧ u ≠ v := by
  have l := Six.lengths S i
  have f := h.kept i 0
  have g := h.kept i 1
  have k := h.kept i 2
  have := h.size
  fin_cases u
  · rcases show (keep S i 1).card = 9 ∨ (keep S i 2).card = 9 by omega with p|p
    · exact ⟨1,p,by decide⟩
    exact ⟨2,p,by decide⟩
  · rcases show (keep S i 0).card = 9 ∨ (keep S i 2).card = 9 by omega with p|p
    · exact ⟨0,p,by decide⟩
    exact ⟨2,p,by decide⟩
  · rcases show (keep S i 0).card = 9 ∨ (keep S i 1).card = 9 by omega with p|p
    · exact ⟨0,p,by decide⟩
    exact ⟨1,p,by decide⟩

theorem MinSet.size_trim (e : Tight S i u) : (trim S i u).card = 9 :=
  le_antisymm (card_image_le.trans e.le)
    (Six.four _ _ (shift h.legal u) (contraction ⟨a,h.expr⟩ i u))

theorem MinSet.inj (e : Tight S i u) : Set.InjOn (del i) ↑(keep S i u) :=
  distinct (i := i) (a := u) (by rw [h.size_trim e]; exact e.le)

theorem MinSet.weights (e : Tight S i u) :
    ∃ b : W → ℚ, IdentityAt (trim S i u) b (-Incidence.slope u * c) ∧
      ∀ z ∈ keep S i u, b (del i z) = wgt a i u z := by
  have inj := h.inj e
  let b (y : W) := ∑ z ∈ keep S i u with del i z = y, wgt a i u z
  have bw (z : V) (hz : z ∈ keep S i u) : b (del i z) = wgt a i u z := by
    apply sum_eq_single z
    · intro y hy n
      exact (n (inj (mem_filter.mp hy).1 hz (mem_filter.mp hy).2)).elim
    exact fun m => (m (mem_filter.mpr ⟨hz,rfl⟩)).elim
  refine ⟨b,?_,bw⟩
  intro X
  change (∑ z ∈ (keep S i u).image (del i), b z * face z X) = _
  rw [sum_image inj]
  let ins (t : ℚ) := Fin.insertNth (α := fun _ => ℚ) i t X
  have eval (t : ℚ) :
      ∑ z ∈ S, a z * ((1 + Incidence.slope (z i) * t) * face (del i z) X) =
        t * (∏ j, X j) + c := by
    have d := h.expr (ins t)
    rw [Fin.prod_univ_succAbove (ins t) i] at d
    unfold face at d
    simp_rw [fun z : V =>
      Fin.prod_univ_succAbove (fun j => 1 + Incidence.slope (z j) * ins t j) i] at d
    simpa [ins,face,del,eraseSite] using d
  calc
    _ = (∑ z ∈ S, a z * ((1 + Incidence.slope (z i) * 1) * face (del i z) X)) -
        (1 + Incidence.slope u) * (∑ z ∈ S,
          a z * ((1 + Incidence.slope (z i) * 0) * face (del i z) X)) := by
      conv_rhs => rw [mul_sum, ← sum_sub_distrib]
      rw [keep,sum_filter]
      apply sum_congr rfl
      intro z hz
      by_cases f : z i = u
      · simp [f]
        ring
      simp only [f, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [bw z (mem_filter.mpr ⟨hz,f⟩)]
      unfold wgt
      ring
    _ = _ := by rw [eval 1,eval 0]; ring

end SignedFaces.Five
