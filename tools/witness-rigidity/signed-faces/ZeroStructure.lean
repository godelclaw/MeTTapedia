import ZeroPartners

/-!
# Shape at zero shift
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev Clean (S : Row) := ∀ w ∈ S, wt w ≠ 0

variable {S : Row} {a : Z → ℚ} {i j : I} {x y z : Z}

theorem low_live (f : z ∈ lower S) (si : i ∈ supp z) : z ∈ Live S i :=
  mem_live.mpr ⟨f,(mem_supp z i).mp si⟩

theorem mem_two (f : z ∈ lower S) (e : supp z = {i,j}) (d : i ≠ j) : z ∈ doubles S :=
  mem_filter.mpr ⟨(mem_filter.mp f).1,show (supp z).card = 2 by rw [e,card_pair d]⟩

theorem double_low (f : z ∈ doubles S) : z ∈ lower S := by
  obtain ⟨m,e⟩ := mem_filter.mp f
  exact low_mem m (by omega)

theorem one_low (f : z ∈ singles S) : z ∈ lower S := by
  obtain ⟨m,e⟩ := mem_filter.mp f
  exact low_mem m (by omega)

variable (h : Zero S a)
include h

theorem Zero.thin : Thin S := by
  intro z m
  by_contra! p
  obtain ⟨i,u⟩ := vanished (mem_filter.mp m).2
  obtain ⟨j,v⟩ := exists_ne i
  obtain ⟨k,w,r⟩ := third i j (by decide)
  have f := triple_away u p
  have t := (h.mate (mem_live.mpr ⟨m,f j v⟩) (mem_live.mpr ⟨m,f k w⟩) r.symm).1
  change 2 < (supp z).card at p
  rw [t,card_pair r.symm] at p
  contradiction

theorem Zero.gap (m : z ∈ S) : wt z ≠ 3 := by
  intro e
  have := h.thin z (low_mem m (by omega))
  omega

theorem Zero.half (k : I) : ∑ z ∈ top S, Incidence.slope (z k) = 0 := by
  have point (z : Z) :
      Incidence.slope (z k) = (if z k = 2 then 1 else 0) - (if z k = 0 then 1 else 0) := by
    generalize z k = v
    fin_cases v <;> norm_num [Incidence.slope,show (0 : Letter) ≠ 2 by decide,
      show (2 : Letter) ≠ 0 by decide,show (1 : Letter) ≠ 2 by decide,
      show (⟨2,by decide⟩ : Letter) = 2 by decide]
  simp_rw [point]
  have t := h.split h.moderate (free_one h.thin k) 2 (by decide)
  have r := h.split h.moderate (free_one h.thin k) 0 (by decide)
  rw [sum_sub_distrib,sum_boole,sum_boole]
  exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → ℚ) (t.trans r.symm))

theorem Zero.have_two : 2 ≤ (doubles S).card := by
  obtain ⟨z,m,i,j,d,p,q⟩ := h.need_pair h.four
  obtain ⟨e,y,my,t,r⟩ := h.mate (mem_live.mpr ⟨m,p⟩) (mem_live.mpr ⟨m,q⟩) d
  have v := card_le_card (insert_subset (mem_two m e d) (singleton_subset_iff.mpr
    (mem_two (mem_live.mp my).1 r d)))
  rwa [card_pair t] at v

theorem Zero.paired (m : z ∈ doubles S) :
    ∃ y ∈ doubles S, z ≠ y ∧ supp y = supp z := by
  obtain ⟨i,j,d,e⟩ := card_eq_two.mp (show (supp z).card = 2 from (mem_filter.mp m).2)
  have f := double_low m
  obtain ⟨_,y,my,n,r⟩ := h.mate (low_live (i := i) f (by simp [e]))
    (low_live (i := j) f (by simp [e])) d
  exact ⟨y,mem_two (mem_live.mp my).1 r d,n,r.trans e.symm⟩

theorem Zero.budget (cl : Clean S) : (doubles S).card ≤ 3 := by
  have p := mass (lower S)
  have u : ∑ i, (keep (lower S) i 1).card ≤ 8 :=
    (sum_le_sum (s := univ) (fun i _ => (h.limit i).2)).trans (by simp [I])
  have t : ∑ z ∈ lower S, (1 + if wt z = 2 then 1 else 0) ≤ ∑ z ∈ lower S, wt z := by
    apply sum_le_sum
    intro z m
    have := cl z (mem_filter.mp m).1
    split_ifs <;> omega
  have e : (lower S).filter (fun z => wt z = 2) = doubles S := by
    ext z
    rw [mem_filter]
    exact ⟨fun ⟨q,r⟩ => mem_filter.mpr ⟨(mem_filter.mp q).1,r⟩,
      fun v => ⟨double_low v,(mem_filter.mp v).2⟩⟩
  rw [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),h.five,sum_boole,e] at t
  have b : 5 + (doubles S).card ≤ 8 := (show 5 + (doubles S).card ≤ _ from t).trans (p.symm.le.trans u)
  omega

theorem Zero.free_double (cl : Clean S) (m : z ∈ doubles S) (e : supp z = {i,j}) (d : i ≠ j) :
    Free S {i,j} := by
  by_contra q
  obtain ⟨x,mx,r⟩ := blocked h.thin d q
  have f : x ∈ doubles S := mem_filter.mpr ⟨(mem_filter.mp mx).1,show (supp x).card = 2 by
    rw [r,card_compl,card_pair d]; decide⟩
  obtain ⟨y,my,n,b⟩ := h.paired m
  obtain ⟨w,mw,v,t⟩ := h.paired f
  have diff : supp z ≠ supp x := by rw [e,r]; intro l; have := congrArg (i ∈ ·) l; simp at this
  have zx : z ≠ x := fun k => diff (by rw [k])
  have zw : z ≠ w := fun k => diff (by rw [k,t])
  have yx : y ≠ x := fun k => diff (by rw [← b,k])
  have yw : y ≠ w := fun k => diff (by rw [← b,k,t])
  have l := (card_le_card (insert_subset m (insert_subset my (insert_subset f
    (singleton_subset_iff.mpr mw))))).trans (h.budget cl)
  simp [n,zx,zw,yx,yw,v] at l

end SignedFaces.Cube
