import PureScores

/-!
# A signed majority forces the eight-full pattern

At a four-site minimum the two restrictions differ by parity. When
one sign occurs four times, the opposite projection is a three-site
minimum. Its full scores are positive, so the majority terms must
already strictly separate the three remaining signs after a shift.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev I := Fin 4
abbrev Z := Words 4
abbrev Row := Finset Z
abbrev hits {n} (S : Finset (Words n)) (i : Fin n) (u : Letter) := S.filter fun z => z i = u
abbrev Tight (S : Row) (i : I) (u : Letter) := (keep S i u).card = 5
abbrev away (i : I) (z : Z) := ∀ j, j ≠ i → z j ≠ 1

structure Nine (S : Row) (a : Z → ℚ) (c : ℚ) : Prop where
  size : S.card = 9
  legal : allowed c
  expr : IdentityAt S a c

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i j : I} {u : Letter} {z : Z}

theorem split_length {n} (T : Finset (Words n)) (j : Fin n) (v : Letter) :
    (hits T j v).card + (keep T j v).card = T.card :=
  card_filter_add_card_filter_not (s := T) fun x => x j = v

theorem away_iff (i : I) (z : Z) : dense (eraseSite i z) ↔ away i z := by
  refine ⟨fun h j ne => ?_,fun h k => h _ (i.succAbove_ne k)⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact h k

theorem scale (u : Letter) (d : u ≠ 1) (v : Letter) (e : v ≠ u) (b : ℚ) :
    Incidence.slope u * (b * (1 + Incidence.slope v * Incidence.slope u)) =
      if v = 1 then -(b * (Incidence.slope v - Incidence.slope u)) else 0 := by
  by_cases q : v = 1
  · subst v
    norm_num [Incidence.slope]
    ring
  rw [signs_ne u v d q (Ne.symm e),neg_mul,sq u d]
  simp [q]

variable (h : Nine S a c)
include h

theorem Nine.nonzero (z : Z) (hz : z ∈ S) : a z ≠ 0 :=
  essential Six.four h.legal h.expr h.size z hz

theorem Nine.count (i : I) (u : Letter) : (hits S i u).card ≤ 4 := by
  have := Six.three.kept h.legal (S := S) ⟨a,h.expr⟩ i u
  have := split_length S i u
  have := h.size
  omega

theorem Nine.tight (i : I) (u : Letter) : Tight S i u ↔ (hits S i u).card = 4 := by
  have := split_length S i u
  have := h.size
  unfold Tight
  omega

theorem Nine.uniform (e : Tight S i u) (hz : z ∈ S) (d : z i ≠ u) :
    dense (eraseSite i z) ∨ unit (eraseSite i z) := by
  have p := contraction (c := c) (S := S) ⟨a,h.expr⟩ i u
  have q : (drop S i u).card = 5 := le_antisymm (card_image_le.trans e.le)
    (Six.three _ _ (shift h.legal u) p)
  exact pure_of_uniform Six.three_uniform (shift h.legal u) p q _
    (mem_image_of_mem _ (mem_filter.mpr ⟨hz,d⟩))

theorem Nine.positive (e : Tight S i u) (hz : z ∈ S) (d : z i ≠ u)
    (f : dense (eraseSite i z)) : weight a i u z * parityOf (eraseSite i z) * 8 = 2 := by
  simpa only [show (2 : ℚ)^3 = 8 by norm_num] using tight_score Six.three Six.three_uniform (by decide)
    h.legal h.expr e (mem_filter.mpr ⟨hz,d⟩) (h.nonzero z hz) f

theorem Nine.slice (i : I) (u : Letter) (x : Point 3) :
    ∑ z ∈ S, a z * ((1 + Incidence.slope (z i) * Incidence.slope u) * value (eraseSite i z) x) =
    Incidence.slope u * parity x + c := by
  let X := Fin.insertNth (α := fun _ => ℚ) i (Incidence.slope u) (sign ∘ x)
  have f := h.expr X
  rw [Fin.prod_univ_succAbove X i] at f
  unfold face at f
  simp_rw [fun z : Z =>
    Fin.prod_univ_succAbove (fun j => 1 + Incidence.slope (z j) * X j) i] at f
  simpa [X,face,eraseSite,parity,value] using f

theorem Nine.majority (e : Tight S i u) (d : u ≠ 1) :
    rising (hits S i u) (eraseSite i) (fun z => Incidence.slope u * a z) := by
  let v := Incidence.slope u
  let f (z : Z) (x : Point 3) :=
    v * (a z * ((1 + Incidence.slope (z i) * v) * value (eraseSite i z) x))
  have whole (x : Point 3) : ∑ z ∈ S, f z x = parity x + v*c := by
    unfold f v
    rw [← mul_sum,h.slice,mul_add,← mul_assoc,sq _ d,one_mul]
  let g (x : Point 3) := eval (hits S i u) (eraseSite i) (fun z => v * a z) x
  have kept (x : Point 3) : ∑ z ∈ hits S i u, f z x = 2 * g x := by
    unfold g eval
    rw [mul_sum]
    apply sum_congr rfl
    intro z hz
    unfold f v
    rw [(mem_filter.mp hz).2,sq _ d]
    ring
  have split (x : Point 3) :
      2 * g x + ∑ z ∈ keep S i u, f z x = parity x + v*c := by
    rw [← kept,← whole]
    exact sum_filter_add_sum_filter_not S (fun z => z i = u) (fun z => f z x)
  intro k y
  let p := plug k true y
  let q := plug k false y
  have pe : parity p = parity y := by simp [p,parity_plug,sign]
  have qe : parity q = -parity y := by simp [q,parity_plug,sign]
  have bad : parity y * ((∑ z ∈ keep S i u, f z p) - ∑ z ∈ keep S i u, f z q) ≤ 0 := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_nonpos
    intro z hz
    obtain ⟨m,n⟩ := mem_filter.mp hz
    rcases h.uniform e m n with r|r
    · have b : 0 ≤ weight a i u z * parityOf (eraseSite i z) := by
        have := h.positive e m n r
        linarith
      have l := val_score r p _ b
      have t := val_score r q _ b
      rw [pe] at l
      rw [qe] at t
      have fx (x : Point 3) :
          f z x = (if z i = 1 then -weight a i u z else 0) * value (eraseSite i z) x := by
        unfold f v
        rw [← mul_assoc (a z),← mul_assoc,scale u d _ n]
      rw [fx,fx]
      split_ifs
      · linarith
      simp
    simp [f,val_unit r]
  have l := split p
  have r := split q
  rw [pe] at l
  rw [qe] at r
  change 0 < parity y * (g p - g q)
  rcases parity_cases y with t|t <;> rw [t] at l r bad ⊢ <;> linarith

theorem Nine.forced (e : Tight S i u) (d : u ≠ 1) (hz : z ∈ S) (v : z i = u) :
    dense z := by
  have p := (h.majority e d).full ((h.tight i u).mp e).le
    (t := z) (mem_filter.mpr ⟨hz,v⟩)
  intro k
  by_cases q : k = i
  · rw [q,v]
    exact d
  exact (away_iff _ _).mp p k q

theorem Nine.others (e : Tight S i u) (d : u ≠ 1) (ne : j ≠ i) :
    (hits S j 1).card = 1 ∧ Tight S j 0 ∧ Tight S j 2 := by
  have p := contraction (c := c) (S := S) ⟨a,h.expr⟩ i u
  have inj := distinct (i := i) (a := u) (U := S) (e.le.trans
    (Six.three _ _ (shift h.legal u) p))
  have g (y : Z) (hy : y ∈ hits S j 1) : y ∈ keep S i u ∧ unit (eraseSite i y) := by
    obtain ⟨m,v⟩ := mem_filter.mp hy
    have q : y i ≠ u := fun w => h.forced e d m w j v
    exact ⟨mem_filter.mpr ⟨m,q⟩,(h.uniform e m q).resolve_left fun w =>
      (away_iff _ _).mp w j ne v⟩
  have l : (hits S j 1).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact inj (g x hx).1 (g y hy).1
      (funext fun k => ((g x hx).2 k).trans ((g y hy).2 k).symm)
  have f := h.count j 0
  have r := h.count j 2
  have q := split_length S j 1
  have a₀ := split_length S j 0
  have a₂ := split_length S j 2
  have s := Six.lengths S j
  have := h.size
  unfold Tight
  omega

theorem Nine.eight (e : Tight S i u) (d : u ≠ 1) :
    (top S).card = 8 ∧ (∀ z ∈ lower S, wt z = 0) ∧ (∀ z ∈ top S, score a z * 8 = 1) := by
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨one,m,p⟩ := h.others e d ne
  have sign (v : Letter) (nv : v ≠ 1) : Tight S j v := by
    fin_cases v
    · exact m
    · exact False.elim (nv rfl)
    exact p
  have all (z : Z) (hz : z ∈ S) : dense z ↔ z j ≠ 1 :=
    ⟨fun f => f j,fun v => h.forced (sign _ v) v hz rfl⟩
  have full : top S = keep S j 1 := filter_congr all
  have count : (top S).card = 8 := by
    rw [full]
    have := split_length S j 1
    have := h.size
    omega
  refine ⟨count,?_,?_⟩
  · intro y hy
    obtain ⟨v,f⟩ := mem_filter.mp hy
    have miss : y j = 1 := by by_contra l; exact f ((all y v).mpr l)
    have q := (h.uniform m v (by rw [miss]; decide)).resolve_left fun w => by
      obtain ⟨k,_,b⟩ := exists_mem_notMem_of_card_lt_card
        (show (insert i {j} : Finset I).card < univ.card from
          (card_insert_le _ _).trans_lt (by simp [I]))
      obtain ⟨ki,kj⟩ : k ≠ i ∧ k ≠ j := by simpa using b
      have nk := (away_iff _ _).mp w k kj
      have t : Tight S k (y k) := by
        obtain ⟨_,l,r⟩ := h.others e d ki
        generalize y k = b at nk ⊢
        fin_cases b <;> first | exact l | exact r | exact False.elim (nk rfl)
      exact f (h.forced t nk v rfl)
    have allzero (k : I) : y k = 1 := by
      by_cases hj : k = j
      · exact hj.symm ▸ miss
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
      exact q t
    simp [wt,allzero]
  intro y hy
  obtain ⟨v,f⟩ := mem_filter.mp hy
  let t := Six.opp (y j)
  have nt : t ≠ 1 := (Six.opp_spec _ (f j)).1
  have dy : y j ≠ t := (Six.opp_spec _ (f j)).2.1.symm
  have k := h.positive (sign t nt) v dy (fun l => f _)
  rw [weight,two_signs t nt (y j) (f j) dy] at k
  rw [score,Fin.prod_univ_succAbove _ j]
  change a y * (Incidence.slope (y j) * parityOf (eraseSite j y)) * 8 = 1
  linarith

end SignedFaces.Cube
