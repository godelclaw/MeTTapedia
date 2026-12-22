import Mathlib.Order.Interval.Finset.Fin
import MettapediaFourColor.LocalCrownWindows

/-!
# A side with one exit is a cyclic interval

Starting at the vertex of the exit and reading backwards, membership
is an initial segment. The seven chord bounds then apply to the
smaller shore.
-/
namespace FourColor.Augment.Local.Crown
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {S : Finset X} {j : Fin 3}

private theorem origin (j : Fin 3) (z : X) : offset j (indexAt j z) 0 = z := by
  change cycleAt j (indexAt j z - 0) = z
  rw [sub_zero,(table_inv j z).2]

private theorem next (o : X) (i : Fin 37) :
    suc j (offset j o i.succ) = offset j o i.castSucc := by
  change cycleAt j (indexAt j (cycleAt j (o-i.succ)) + 1) = cycleAt j (o-i.castSucc)
  rw [(table_inv _ _).1,(show ∀ x : Fin 37, x.succ = x.castSucc + 1 by decide +kernel) i,
    ← sub_sub,sub_add_cancel]

private theorem earlier (z : X) (h : ∀ x ∈ exits S (suc j), x = z)
    (i : X) (m : offset j (indexAt j z) i ∈ S) :
    ∀ k ≤ i, offset j (indexAt j z) k ∈ S := by
  induction i using Fin.induction with
  | zero =>
    intro k t
    have e : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero t)
    exact e.symm ▸ m
  | succ i ih =>
    intro k t
    by_cases q : k = i.succ
    · exact q.symm ▸ m
    refine ih ?_ k (Nat.le_of_lt_succ
      (show k.val < i.val + 1 from lt_of_le_of_ne t (fun h => q (Fin.ext h))))
    rw [← next]
    by_contra v
    have e := h _ (exit.mpr ⟨m,v⟩)
    have f : offset j (indexAt j z) i.succ = offset j (indexAt j z) 0 := by
      exact e.trans (origin j z).symm
    have := (offset j (indexAt j z)).injective f
    exact i.succ_ne_zero this

theorem exit_pos (t : S.Nonempty) (u : Sᶜ.Nonempty) (j : Fin 3) :
    0 < (exits S (suc j)).card := by
  obtain ⟨x,m⟩ := t
  obtain ⟨z,f⟩ := u
  by_contra! h
  have none : ∀ a ∈ exits S (suc j), a = z :=
    fun _ e => (h.not_gt (Finset.card_pos.mpr ⟨_,e⟩)).elim
  obtain ⟨i,rfl⟩ := (offset j (indexAt j z)).surjective x
  have b := earlier z none i m 0 (Nat.zero_le i.val)
  rw [origin] at b
  exact Finset.mem_compl.mp f b

theorem interval (e : (exits S (suc j)).card = 1) :
    ∃ o, ∀ k, offset j o k ∈ S ↔ k.val < S.card := by
  obtain ⟨z,a⟩ := Finset.card_eq_one.mp e
  have h : ∀ x ∈ exits S (suc j), x = z := by simp [a]
  let g := offset j (indexAt j z)
  let A := S.image g.symm
  have w (i : X) : i ∈ A ↔ g i ∈ S := by
    constructor
    · intro m
      obtain ⟨x,y,rfl⟩ := Finset.mem_image.mp m
      rwa [Equiv.apply_symm_apply]
    exact fun m => Finset.mem_image.mpr ⟨_,m,g.symm_apply_apply _⟩
  have n : A.Nonempty :=
    ⟨0,(w 0).mpr (by rw [show g 0 = z from origin _ _]; exact
      (exit.mp (show z ∈ exits S (suc j) by simp [a])).1)⟩
  let m := A.max' n
  have eq : A = Finset.Iic m := by
    ext i
    refine ⟨fun q => Finset.mem_Iic.mpr (Finset.le_max' _ _ q),fun q => (w i).mpr ?_⟩
    exact earlier z h m ((w m).mp (Finset.max'_mem A n)) _ (Finset.mem_Iic.mp q)
  have size := Finset.card_image_of_injective S g.symm.injective
  change A.card = S.card at size
  rw [eq,Fin.card_Iic] at size
  refine ⟨indexAt j z,fun k => ?_⟩
  change g k ∈ S ↔ _
  rw [← w,eq,Finset.mem_Iic]
  rw [← size]
  exact Nat.lt_succ_iff.symm

private theorem window {o : X} (h : ∀ k, offset j o k ∈ S ↔ k.val < S.card)
    (small : S.card ≤ 19) (a b : ℕ) (u : a ≤ S.card) (v : S.card ≤ b) :
    (escapes j o a b).card ≤ (exits S (chord j)).card := by
  have lt (i) (m : i ∈ escapes j o a b) : i < S.card :=
    lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp m).1) u
  have val (i) (m : i ∈ escapes j o a b) : (Fin.ofNat 38 i).val = i := by
    have := lt i m
    exact Nat.mod_eq_of_lt (by omega)
  apply Finset.card_le_card_of_injOn (fun i : ℕ => offset j o (Fin.ofNat 38 i))
  · intro i m
    refine exit.mpr ⟨(h _).mpr (by rw [val _ m]; exact lt i m),?_⟩
    have d := v.trans (Finset.mem_filter.mp m).2
    have e := mt (h _).mp d.not_gt
    rwa [Equiv.apply_symm_apply] at e
  · intro x l y r w
    have := congrArg Fin.val ((offset j o).injective w)
    exact (val _ l).symm.trans (this.trans (val _ r))

theorem small_interval (s : S.card ≤ 19) (e : (exits S (suc j)).card = 1)
    (c : (Cover.border near S).card ≤ 5) :
    S.card ≤ 5 ∧ ((Cover.border near S).card ≤ 4 → S.card ≤ 2) := by
  obtain ⟨o,h⟩ := interval e
  obtain ⟨a,b,d,f,l,n,t⟩ := windows j o
  have w := window h s
  have := cycle_cost S j
  have x := w 3 4
  have x := w 5 5
  have x := w 6 7
  have x := w 8 9
  have x := w 10 12
  have x := w 13 16
  have x := w 17 19
  omega

end FourColor.Augment.Local.Crown
