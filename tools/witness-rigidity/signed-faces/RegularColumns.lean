import NeutralCollision

/-!
# Four-site regular columns

A column has a signed majority, a neutral majority, or equal counts.
In the last case the two signed contractions have nonnegative full
scores. A row missing only this column would give opposite scores.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {c : ℚ} {z : Z} {i : I} {u : Letter}

theorem parity_ne {n} {y : Words n} (f : dense y) : parityOf y ≠ 0 := by
  rw [← parity_read f]
  exact left_ne_zero_of_mul (by rw [parity_sq]; decide : parity (readAt y) * parity (readAt y) ≠ 0)

def Mild (S : Row) := ∀ i u, u ≠ 1 → ¬Tight S i u

variable (h : Nine S a c)
include h

theorem Nine.nonneg (l : (keep S i u).card ≤ 6) (hz : z ∈ S) (d : z i ≠ u)
    (f : dense (eraseSite i z))
    (inj : ∀ y ∈ keep S i u, eraseSite i y = eraseSite i z → y = z) :
    0 ≤ weight a i u z * parityOf (eraseSite i z) := by
  let b (y : Y) := ∑ x ∈ keep S i u with eraseSite i x = y, weight a i u x
  have g : Tiny (drop S i u) b (-Incidence.slope u * c) :=
    ⟨card_image_le.trans l,shift h.legal u,grouped h.expr i u⟩
  have m : z ∈ keep S i u := mem_filter.mpr ⟨hz,d⟩
  have e : b (eraseSite i z) = weight a i u z := by
    apply sum_eq_single z
    · intro y hy n
      exact (n (inj _ (mem_filter.mp hy).1 (mem_filter.mp hy).2)).elim
    exact fun q => (q (mem_filter.mpr ⟨m,rfl⟩)).elim
  have v := g.nonneg (mem_image_of_mem _ m) f
  unfold score at v
  rw [e] at v
  exact v

theorem Nine.no_missing (e : EvenAt S i) (hz : z ∈ S) (v : z i = 1) (f : away i z) :
    False := by
  have p (u : Letter) (d : (1 : Letter) ≠ u) :
      0 ≤ weight a i u z * parityOf (eraseSite i z) := by
    apply h.nonneg _ hz (v ▸ d) ((away_iff _ _).mpr f)
    · exact fun _ m => h.unique e hz v (mem_filter.mp m).1
    have := split_length S i u
    have := e u
    have := h.size
    omega
  have l := p 0 (by decide)
  have r := p 2 (by decide)
  norm_num [weight,v,Incidence.slope] at l r
  exact mul_ne_zero (h.nonzero _ hz) (parity_ne ((away_iff _ _).mpr f)) (by linarith)

theorem Nine.cases (m : Mild S) (i : I) : Tight S i 1 ∨ EvenAt S i := by
  have x := m i 0 (by decide)
  have z := m i 2 (by decide)
  have t := Six.lengths S i
  have v := h.size
  have p := h.count i 0
  have q := h.count i 2
  have u := h.count i 1
  have := split_length S i 0
  have := split_length S i 1
  have := split_length S i 2
  unfold Tight at *
  by_cases e : (keep S i 1).card = 5
  · exact .inl e
  right
  intro b
  rcases show b = 0 ∨ b = 1 ∨ b = 2 by fin_cases b <;> simp with r|r|r <;> rw [r] <;> omega

theorem Nine.tight_low (e : Tight S i 1) (hz : z ∈ lower S) (v : z i ≠ 1) :
    ∀ j, j ≠ i → z j = 1 := by
  obtain ⟨m,d⟩ := mem_filter.mp hz
  exact (blank_away _ _).mp ((h.uniform e m v).resolve_left fun f =>
    d (fun j => if q : j = i then by rw [q]; exact v else (away_iff _ _).mp f j q))

theorem Nine.tight_full (e : Tight S i 1) :
    (top S).card = 4 ∧ ∀ z ∈ top S, score a z * 4 = 1 := by
  have p := contraction (S := S) (c := c) ⟨a,h.expr⟩ i 1
  have inj := distinct (i := i) (a := 1) (U := S) (e.le.trans
    (Six.three _ _ (shift h.legal 1) p))
  let T := keep S i 1
  let R := drop S i 1
  have t : T.card = 5 := e
  have r : R.card = 5 := le_antisymm (card_image_le.trans t.le) (Six.three _ _ (shift h.legal 1) p)
  have q := Six.lengths R 0
  have l : 3 ≤ (keep R 0 0).card := Six.two.kept (shift h.legal 1) p 0 0
  have v : 3 ≤ (keep R 0 2).card := Six.two.kept (shift h.legal 1) p 0 2
  have w := split_length R 0 1
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (hits R 0 1).card by omega)
  obtain ⟨m,b⟩ := mem_filter.mp mx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  have uy := (h.uniform e (mem_filter.mp hy).1 (mem_filter.mp hy).2).resolve_left fun f => f 0 b
  have eq : top S = T.erase y := by
    ext z
    rw [top,mem_filter,mem_erase]
    constructor
    · rintro ⟨m,f⟩
      exact ⟨fun g => f (i.succAbove 0) (g.symm ▸ uy 0),mem_filter.mpr ⟨m,f i⟩⟩
    rintro ⟨n,m⟩
    obtain ⟨s,d⟩ := mem_filter.mp m
    have a' := (h.uniform e s d).resolve_right fun u =>
      n (inj m hy (funext fun k => (u k).trans (uy k).symm))
    exact ⟨s,fun j => if f : j = i then by rw [f]; exact d else (away_iff _ _).mp a' j f⟩
  refine ⟨by rw [eq,card_erase_of_mem hy]; exact congrArg (· - 1) t,?_⟩
  intro z hz
  obtain ⟨m,f⟩ := mem_filter.mp hz
  have g := h.positive e m (f i) (fun _ => f _)
  rw [neutral_score] at g
  linarith

end SignedFaces.Cube
