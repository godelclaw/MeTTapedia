import FiveColumns

/-!
# Five-site equality at zero shift

Every signed minimum deletion has four full words. The four-site
zero-shift data first imply orthogonal full columns and the absence of
triples, then lift paired doubletons without changing their support.
-/

namespace SignedFaces.Five

open Finset Incidence

variable {S : R} {a : V → ℚ} {i j : D} {u : Letter} {z y : V}

theorem inactive {n} {x : Words n} (w : wt x < n) : ∃ k, x k = 1 := by
  by_contra e
  have f : dense x := fun k h => e ⟨k,h⟩
  exact w.ne ((all_sites _).mpr f)

theorem low_mem {n} {T : Finset (Words n)} {x : Words n} (hx : x ∈ T)
    (w : wt x < n) : x ∈ lower T :=
  mem_filter.mpr ⟨hx,fun f => w.ne ((all_sites _).mpr f)⟩

theorem signs_ne (u v : Letter) (d : u ≠ 1) (e : v ≠ 1) (f : u ≠ v) :
    Incidence.slope v = -Incidence.slope u := (Six.slopes_pair _ _ d e f).2

theorem origin (i : D) (x : V) (q : x i = 1) (a : V → ℚ) (u : Letter) :
    wgt a i u x = -(Incidence.slope u) * a x := by
  simp only [wgt,q,show Incidence.slope 1 = 0 by norm_num [Incidence.slope]]
  ring

theorem nz_slope (d : u ≠ 1) : Incidence.slope u ≠ 0 := by
  rcases Six.signs u d with e|e <;> rw [e] <;> norm_num

structure Center (S : R) (a : V → ℚ) : Prop extends MinSet S a 0 where
  regular : Regular
  balanced : Balanced

variable (h : Center S a)
include h

theorem Center.small (e : Tight S i u) (d : u ≠ 1) :
    ∃ b : W → ℚ, AtZero (trim S i u) b ∧
      ∀ z ∈ keep S i u, b (del i z) = wgt a i u z := by
  obtain ⟨b,hb,r⟩ := h.weights e
  rw [mul_zero] at hb
  exact ⟨b,h.balanced _ _ (h.size_trim e) hb
    ((h.top_size e).trans (h.signed_count h.regular e d)),r⟩

theorem Center.shape (hz : z ∈ S) : dense z ∨ wt z ≤ 2 := by
  have le : wt z ≤ 5 := (card_filter_le _ _).trans (by simp)
  by_cases f : wt z = 5
  · exact .inl ((all_sites z).mp f)
  obtain ⟨k,n⟩ := inactive (show wt z < 5 by omega)
  obtain ⟨u,e,d⟩ := h.cover k 1
  obtain ⟨b,hb,_⟩ := h.small e d.symm
  have m : del k z ∈ trim S k u := mem_image_of_mem (del k)
    (mem_filter.mpr ⟨hz,n.symm ▸ d⟩)
  have size := del_size k z
  rw [n] at size
  have g := hb.gap _ m
  have v : wt (del k z) ≠ 4 := fun w =>
    h.clear h.regular hz ((dense_del k z).mp ((all_sites _).mp w)) n
  right
  simp only [↓reduceIte] at size
  omega

theorem Center.sum_column (k : D) : ∑ z ∈ top S, Incidence.slope (z k) = 0 := by
  have point (z : V) :
      Incidence.slope (z k) = (if z k = 2 then 1 else 0) - (if z k = 0 then 1 else 0) := by
    generalize z k = v
    fin_cases v <;> norm_num [Incidence.slope,show (0 : Letter) ≠ 2 by decide,
      show (2 : Letter) ≠ 0 by decide,show (1 : Letter) ≠ 2 by decide,
      show (⟨2,by decide⟩ : Letter) = 2 by decide]
  simp_rw [point]
  have t := h.half h.regular k 2 (by decide)
  have r := h.half h.regular k 0 (by decide)
  rw [sum_sub_distrib,sum_boole,sum_boole]
  exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → ℚ) (t.trans r.symm))

theorem Center.orthogonal (j k : D) (ne : j ≠ k) :
    ∑ z ∈ top S, Incidence.slope (z j) * Incidence.slope (z k) = 0 := by
  obtain ⟨u,e,d⟩ := h.cover j 1
  obtain ⟨b,hb,_⟩ := h.small e d.symm
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ne.symm
  have cut_eq : cut (keep S j u) j = keep (top S) j u := by
    ext z
    constructor
    · intro hz
      obtain ⟨m,w⟩ := mem_filter.mp hz
      obtain ⟨p,q⟩ := mem_filter.mp m
      have g : dense z := fun k => if v : k = j then by rw [v]; exact h.clear h.regular p w
        else w k v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨p,g⟩,q⟩
    exact fun hz => mem_cut (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have f := hb.half t
  change (∑ z ∈ top ((keep S j u).image (del j)), _) = 0 at f
  unfold cut at cut_eq
  rw [top_cut,sum_image ((h.inj e).mono (filter_subset _ _)),cut_eq] at f
  let k := j.succAbove t
  have g : ∑ z ∈ keep (top S) j u, Incidence.slope (z k) = 0 := f
  have p := h.sum_column k
  calc
    _ = Incidence.slope u * (∑ z ∈ top S, Incidence.slope (z k)) -
        2 * Incidence.slope u * ∑ z ∈ keep (top S) j u, Incidence.slope (z k) := by
      rw [keep,sum_filter,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro z hz
      by_cases eq : z j = u
      · simp [eq,k]
      have r := signs_ne u (z j) d.symm ((mem_filter.mp hz).2 j) (Ne.symm eq)
      simp [r,eq,k]
      ring
    _ = 0 := by rw [g,p]; ring

theorem Center.twos (d : u ≠ 1) :
    doubles (trim S i u) = (fibre (doubles S) i 1).image (del i) := by
  change doubles ((keep S i u).image (del i)) = _
  rw [doubles,filter_image]
  congr 1
  ext z
  simp only [keep,doubles,fibre,mem_filter]
  constructor
  · rintro ⟨⟨m,_⟩,w⟩
    have l := del_size i z
    rcases h.shape m with r|r
    · have := (all_sites _).mpr r
      split_ifs at l <;> omega
    by_cases q : z i = 1
    · simp [q,w] at l
      exact ⟨⟨m,l⟩,q⟩
    simp [q,w] at l
    omega
  rintro ⟨⟨m,l⟩,q⟩
  exact ⟨⟨m,by rw [q]; exact Ne.symm d⟩,by simpa [q,l] using (del_size i z).symm⟩

omit h in
theorem supp_eq (zn : z i = 1) (yn : y i = 1) : supp (del i z) = supp (del i y) ↔
    supp z = supp y := by
  have x : i ∉ supp z := fun m => (mem_supp z _).mp m zn
  have l : i ∉ supp y := fun m => (mem_supp y _).mp m yn
  rw [← (image_injective (Fin.succAbove_right_injective (p := i))).eq_iff,
    supp_del,supp_del,erase_eq_of_notMem x,erase_eq_of_notMem l]

theorem Center.opposite (hz : z ∈ lower S) (hy : y ∈ lower S)
    (ne : y ≠ z) (q : supp y = supp z) (i : D) (e : i ∈ supp z) :
    Incidence.slope (y i) = -Incidence.slope (z i) := by
  have v := (mem_supp z i).mp e
  apply signs_ne _ _ v ((mem_supp y i).mp (by rwa [q]))
  intro p
  exact ne (card_le_one.mp (h.low_one h.regular i (z i) v) y
    (mem_filter.mpr ⟨hy,p.symm⟩) z (mem_filter.mpr ⟨hz,rfl⟩))

theorem Center.unique (hz : z ∈ lower S) (hy : y ∈ lower S) (ne : y ≠ z)
    (q : supp y = supp z) (pos : 0 < wt z) (x : V) (hx : x ∈ S) (p : supp x = supp z) :
    x = y ∨ x = z := by
  by_cases eq : x = z
  · exact .inr eq
  have lx : x ∈ lower S := by
    refine mem_filter.mpr ⟨hx,fun f => (mem_filter.mp hz).2 ?_⟩
    rw [← all_sites,← (show wt x = wt z from congrArg Finset.card p)]
    exact (all_sites _).mpr f
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (supp z).card from pos)
  have nx := (mem_supp x i).mp (by rwa [p])
  have ny := (mem_supp y i).mp (by rwa [q])
  have f := (h.opposite hz lx eq p i m).trans (h.opposite hz hy ne q i m).symm
  have w : x i = y i := by
    by_contra v
    have := signs_ne (x i) (y i) nx ny v
    apply nz_slope nx
    linarith
  exact .inl (card_le_one.mp (h.low_one h.regular i (y i) ny) x
    (mem_filter.mpr ⟨lx,w⟩) y (mem_filter.mpr ⟨hy,rfl⟩))

def noConst (S : R) := ∀ z ∈ S, 0 < wt z

theorem Center.mateAt (hz : z ∈ doubles S) {k : D} (q : z k = 1) :
    ∃ y ∈ doubles S, y ≠ z ∧ supp y = supp z ∧
      (noConst S → (∀ w ∈ singles S, w k = 1) → a y = a z) := by
  obtain ⟨m,l⟩ := mem_filter.mp hz
  obtain ⟨u,e,d⟩ := h.cover k 1
  obtain ⟨b,hb,r⟩ := h.small e d.symm
  have dy : del k z ∈ doubles (trim S k u) := by
    rw [h.twos d.symm]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,q⟩)
  obtain ⟨x,hx,ne,p,g⟩ := hb.mates _ dy
  have wx := congrArg Finset.card p
  have t : x ∈ doubles (trim S k u) :=
    mem_filter.mpr ⟨hx,Eq.trans (show wt x = wt (del k z) from wx) (mem_filter.mp dy).2⟩
  rw [h.twos d.symm] at t
  obtain ⟨y,hy,rfl⟩ := mem_image.mp t
  obtain ⟨ly,ny⟩ := mem_filter.mp hy
  refine ⟨y,ly,fun v => ne (congrArg (del k) v),(supp_eq ny q).mp p,?_⟩
  intro none nq
  have bx := g (by
    intro w hw f
    obtain ⟨t,mt,rfl⟩ := mem_image.mp hw
    have ts := (mem_filter.mp mt).1
    have pos := none t ts
    have s := del_size k t
    by_cases v : t k = 1
    · simp [v,f] at s
      omega
    simp [v,f] at s
    exact v (nq t (mem_filter.mpr ⟨ts,s⟩)))
  rw [r y (mem_filter.mpr ⟨(mem_filter.mp ly).1,by rw [ny]; exact d⟩),
    r z (mem_filter.mpr ⟨m,by rw [q]; exact d⟩),origin k y ny,origin k z q] at bx
  exact mul_left_cancel₀ (neg_ne_zero.mpr (nz_slope d.symm)) bx

theorem Center.mate (hz : z ∈ doubles S) : ∃ y ∈ doubles S, y ≠ z ∧ supp y = supp z := by
  obtain ⟨k,q⟩ := inactive (show wt z < 5 by rw [(mem_filter.mp hz).2]; decide)
  obtain ⟨y,hy,ne,p,_⟩ := h.mateAt hz q
  exact ⟨y,hy,ne,p⟩

end SignedFaces.Five
