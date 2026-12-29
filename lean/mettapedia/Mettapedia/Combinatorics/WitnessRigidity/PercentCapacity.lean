import Mettapedia.Combinatorics.WitnessRigidity.PercentFiber

/-!
# A logarithmic bound for arbitrary covers by passing histories
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

variable {C : Type*} [Fintype C] {paint : I × I → C}

variable {z ε : ℝ}

variable [Nonempty I]

variable {Y : Type*} [Fintype Y]

def fields (b c : ℕ) := 12 * b^2 * (c+2)

theorem record_count (n : ℕ) (B C : Type*) [Fintype B] [Fintype C] :
    Fintype.card (Record n B C) = (n+1)^fields (Fintype.card B) (Fintype.card C) := by
  simp only [Record,Fintype.card_fun,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,
    Fintype.card_fin,fields,← pow_add,← pow_mul]
  congr 1
  ring

omit [Fintype B] [Fintype C] [Nonempty I] in
theorem thick (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) {f : Y → Bits I → Prop}
    (hu : 1/200 ≤ bulk (source G) (Plenty G))
    (hc : ∀ x, Legal G x → Plenty G x → ∃ y, f y x) :
    ∃ y, 0 < bulk (source G) (f y) ∧
      1 - Real.log (bulk (source G) (f y)) ≤ 200 + Real.log (Fintype.card Y) := by
  have hp := source_law hs hl
  have hh := hu.trans (cover hp.pos (f := f) fun x hx => hc x (hp.support hx).1)
  have hy : (univ : Finset Y).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hh
    norm_num at hh
  obtain ⟨y,_,hz⟩ := exists_max_image univ (fun y => bulk (source G) (f y)) hy
  have hb : (1:ℝ) ≤ 200 * Fintype.card Y * bulk (source G) (f y) := by
    have hg := hh.trans (sum_le_sum hz)
    rw [sum_const,card_univ,nsmul_eq_mul] at hg
    linarith
  have ht : 0 < bulk (source G) (f y) := by
    by_contra! hn
    linarith only [hb,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 200 * (Fintype.card Y : ℝ) by positivity) hn]
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast (show 0 < Fintype.card Y by
    simpa using card_pos.mpr hy)
  have hg := Real.log_le_log one_pos hb
  rw [Real.log_one,Real.log_mul (by positivity) ht.ne',
    Real.log_mul (by norm_num) hY.ne'] at hg
  exact ⟨y,ht,by linarith only [hg,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200)]⟩

theorem capacity [Nonempty Y] (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    {blocks : Y → B → Block I} (hc : ∀ y, Correct G (blocks y))
    (hb : ∀ x, Legal G x → ∃ y, Allowance (blocks y) x k) :
    (Fintype.card I : ℝ) < amplitude (Fintype.card B) (Fintype.card C) *
      (200 + Real.log (Fintype.card Y) + fields (Fintype.card B) (Fintype.card C) *
        Real.log (Fintype.card I + 1)) := by
  let f := fun (y : Y × Record (Fintype.card I) B C) x =>
    Plenty G x ∧ Allowance (blocks y.1) x k ∧ record G side paint (blocks y.1) x = y.2
  obtain ⟨⟨y,r⟩,hp,hq⟩ := thick hg.sym (fun i hi => hg.across i i hi rfl) (f := f)
    (plenty hg.toSparse hk hg.across hr Fintype.card_pos) (by
      intro x hx ht
      obtain ⟨y,hy⟩ := hb x hx
      exact ⟨(y,record G side paint (blocks y) x),ht,hy,rfl⟩)
  obtain ⟨x,_,ht,hx,he⟩ := from_bulk hp
  have hh := rare_record hg (hc y) ht hx (fun u hu => ⟨hu.2.1.pass,hu.2.2.trans he.symm⟩) hp
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod,record_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,← add_assoc] at hq
  exact hh.trans_le (mul_le_mul_of_nonneg_left hq (by positivity))

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
