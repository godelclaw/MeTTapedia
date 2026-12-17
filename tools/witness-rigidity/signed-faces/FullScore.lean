import FourProfiles

/-!
# Comparing top coefficients of overlapping contractions

A neutral contraction preserves the full score. A signed contraction
doubles it. Projecting a row missing the deleted site would instead
give opposite scores in the two signed contractions.
-/

namespace SignedFaces.Five

open Finset Incidence

variable {S : R} {a : V → ℚ} {c : ℚ} {i : D} {u : Letter} {z : V}

theorem top_one (S : R) (i : D) : cut (keep S i 1) i = top S := by
  ext z
  simp only [top,cut,keep,mem_filter]
  exact ⟨fun ⟨⟨m,ne⟩,w⟩ => ⟨m,fun j => if e : j = i then by rw [e]; exact ne else w j e⟩,
    fun ⟨m,w⟩ => ⟨⟨m,w i⟩,fun j _ => w j⟩⟩

theorem mem_cut (hz : z ∈ top S) (d : z i ≠ u) : z ∈ cut (keep S i u) i := by
  obtain ⟨m,f⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,d⟩,fun j _ => f j⟩

theorem score_all (a : V → ℚ) (i : D) (z : V) :
    score a z = a z * (Incidence.slope (z i) * ∏ j, Incidence.slope (del i z j)) := by
  rw [score,Fin.prod_univ_succAbove _ i]
  rfl

abbrev opp (u : Letter) := Six.opp u

theorem two_signs (u : Letter) (e : u ≠ 1) (v : Letter) (f : v ≠ 1) (d : v ≠ u) :
    Incidence.slope u = -Incidence.slope v := by
  exact (Six.slopes_pair v u f e d).2

theorem signed_all {F : R} {i : D} {u : Letter} (d : u ≠ 1)
    (f : ∀ z ∈ F, openAt i z → z i ≠ 1) :
    cut (keep F i u) i = fibre (top F) i (opp u) := by
  ext z
  simp only [cut,keep,top,fibre,mem_filter]
  obtain ⟨_,q,r⟩ := Six.opp_spec u d
  constructor
  · rintro ⟨⟨m,v⟩,w⟩
    have e := f z m w
    exact ⟨⟨m,fun j => if p : j = i then by rw [p]; exact e else w j p⟩,r _ e v⟩
  rintro ⟨⟨m,w⟩,v⟩
  exact ⟨⟨m,v.symm ▸ q⟩,fun j _ => w j⟩

theorem split_top (S : R) (i : D) (u : Letter) (e : u ≠ 1) :
    (fibre (top S) i u).card + (fibre (top S) i (opp u)).card = (top S).card := by
  have g : fibre (top S) i (opp u) = (top S).filter fun z => ¬z i = u := by
    apply filter_congr
    intro z hz
    exact ⟨fun q => q.symm ▸ (Six.opp_spec u e).2.1,fun v =>
      (Six.opp_spec u e).2.2 _ ((mem_filter.mp hz).2 i) v⟩
  rw [g]
  exact card_filter_add_card_filter_not (s := top S) fun z => z i = u

variable (h : MinSet S a c)
include h

theorem MinSet.top_size (e : Tight S i u) :
    (top (trim S i u)).card = cnt S i u := by
  change (top ((keep S i u).image (del i))).card = _
  rw [top_cut,card_image_iff.mpr ((h.inj e).mono (filter_subset _ _))]

theorem MinSet.head (reg : Regular) (e : Tight S i u) :
    ∃ b : W → ℚ, Header (trim S i u) b ∧
      ∀ z ∈ keep S i u, b (del i z) = wgt a i u z := by
  obtain ⟨b,hb,r⟩ := h.weights e
  exact ⟨b,reg _ _ _ (shift h.legal u) (h.size_trim e) hb,r⟩

theorem MinSet.opts (reg : Regular) (e : Tight S i u) : cnt S i u = 4 ∨ cnt S i u = 8 := by
  obtain ⟨b,hb,_⟩ := h.head reg e
  rw [← h.top_size e]
  exact hb.size

theorem MinSet.product (reg : Regular) (e : Tight S i u) (hz : z ∈ cut (keep S i u) i) :
    a z * (Incidence.slope (z i) - Incidence.slope u) *
      (∏ j, Incidence.slope (del i z j)) * (cnt S i u : ℚ) = 1 := by
  obtain ⟨b,hb,r⟩ := h.head reg e
  obtain ⟨m,w⟩ := mem_filter.mp hz
  have v := hb.main (del i z) (mem_filter.mpr
    ⟨mem_image_of_mem (del i) m,(dense_del _ _).mpr w⟩)
  rwa [h.top_size e,score,r z m] at v

theorem MinSet.from_zero (reg : Regular) (e : Tight S i 1) (hz : z ∈ top S) :
    score a z * ((top S).card : ℚ) = 1 := by
  have p := h.product reg e (mem_cut hz ((mem_filter.mp hz).2 i))
  rw [score_all a i,← mul_assoc]
  simpa only [cnt,top_one,show Incidence.slope 1 = 0 by norm_num [Incidence.slope],
    sub_zero] using p

theorem MinSet.from_sign (reg : Regular) (e : Tight S i u) (nu : u ≠ 1)
    (hz : z ∈ top S) (d : z i ≠ u) : 2 * score a z * (cnt S i u : ℚ) = 1 := by
  have p := h.product reg e (mem_cut hz d)
  rw [two_signs _ nu _ ((mem_filter.mp hz).2 i) d] at p
  rw [score_all a i,← p]
  ring

theorem MinSet.present (reg : Regular) (e : Tight S i 0) (f : Tight S i 2)
    (hz : z ∈ S) (w : openAt i z) : z i ≠ 1 := by
  intro q
  have p := h.product reg e (z := z) (mem_filter.mpr
    ⟨mem_filter.mpr ⟨hz,by rw [q]; decide⟩,w⟩)
  have r := h.product reg f (z := z) (mem_filter.mpr
    ⟨mem_filter.mpr ⟨hz,by rw [q]; decide⟩,w⟩)
  rcases h.opts reg e with m|m <;> rcases h.opts reg f with n|n <;>
    norm_num [q,Incidence.slope,m,n] at p r <;> linarith

theorem MinSet.signs (i : D) (e : ¬Tight S i 1) : Tight S i 0 ∧ Tight S i 2 := by
  have l := Six.lengths S i
  have f := h.kept i 0
  have g := h.kept i 1
  have k := h.kept i 2
  have := h.size
  unfold Tight at *
  omega

theorem MinSet.normal_site (reg : Regular) (e : Tight S i u) (d : u ≠ 1)
    (all : ∀ z ∈ S, openAt i z → z i ≠ 1) : cnt S i u = 4 := by
  rcases h.opts reg e with t|t
  · exact t
  have cap := (card_le_card (filter_subset_filter (fun z : V => z i = opp u)
    (show top S ⊆ S from filter_subset _ _))).trans (h.cap i (opp u))
  unfold cnt at t
  rw [signed_all d all] at t
  exact False.elim ((show ¬(8 : ℕ) ≤ 5 by decide) (t ▸ cap))

theorem MinSet.eight (reg : Regular) : (top S).card = 8 := by
  by_cases e : Tight S 0 1
  · have t := h.opts reg e
    unfold cnt at t
    rw [top_one] at t
    rcases t with t|t
    · exfalso
      have uniq : (top S).card ≤ 1 := by
        apply card_le_one.mpr
        intro z hz y hy
        funext j
        obtain ⟨u,eu,nu⟩ := h.cover j 1
        have fixed : ∀ v ∈ top S, v j = u := by
          intro v hv
          by_contra d
          have s := h.from_zero reg e hv
          have r := h.from_sign reg eu nu.symm hv d
          rcases h.opts reg eu with b|b <;> norm_num [b,t] at s r <;> linarith
        exact (fixed z hz).trans (fixed y hy).symm
      omega
    exact t
  obtain ⟨l,r⟩ := h.signs 0 e
  have a₀ (z : V) := h.present reg l r (z := z)
  have x := h.normal_site reg l (by decide) a₀
  have y := h.normal_site reg r (by decide) a₀
  unfold cnt at x y
  rw [signed_all (by decide : (0 : Letter) ≠ 1) a₀] at x
  rw [signed_all (by decide : (2 : Letter) ≠ 1) a₀] at y
  have p := split_top S 0 0 (by decide)
  rw [show opp 2 = 0 by decide] at y
  omega

theorem MinSet.score8 (reg : Regular) (hz : z ∈ top S) : score a z * 8 = 1 := by
  by_cases e : Tight S 0 1
  · have x := h.from_zero reg e hz
    rw [h.eight reg] at x
    exact_mod_cast x
  obtain ⟨l,r⟩ := h.signs 0 e
  obtain ⟨u,eu,nu⟩ : ∃ u, Tight S 0 u ∧ u ≠ 1 ∧ z 0 ≠ u := by
    by_cases v : z 0 = 0
    · exact ⟨2,r,by decide,by rw [v]; decide⟩
    exact ⟨0,l,by decide,v⟩
  have n := h.normal_site reg eu nu.1 (fun _ => h.present reg l r)
  have f := h.from_sign reg eu nu.1 hz nu.2
  rw [n] at f
  norm_num at f
  linarith

theorem MinSet.signed_count (reg : Regular) (e : Tight S i u) (d : u ≠ 1) :
    cnt S i u = 4 := by
  obtain ⟨z,hz,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (fibre S i u).card < (top S).card from
      (h.cap i u).trans_lt (by rw [h.eight reg]; decide))
  have ne : z i ≠ u := fun v => n (mem_filter.mpr ⟨(mem_filter.mp hz).1,v⟩)
  have f := h.from_sign reg e d hz ne
  have g := h.score8 reg hz
  rcases h.opts reg e with b|b
  · exact b
  rw [b] at f
  norm_num at f
  exfalso
  linarith

end SignedFaces.Five
