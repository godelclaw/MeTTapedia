import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportCap

/-!
# The leading constant for bounded repetitions is optimal
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {n : ℕ}

theorem piece_cap (i : Fin n) (b : Bool) :
    Capped (denom (n-(i.val+1))) (2^(n-(i.val+1))) (piece i b) := by
  refine ⟨tail_counts _ _ _,?_⟩
  have hn : (0:ℝ) < denom (n-(i.val+1)) := by exact_mod_cast denom_pos _
  rintro ⟨l,c,x⟩
  have he : freq (i.val+1) l.val ≤ 2^(n-(i.val+1)) := by
    unfold freq
    split
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.zero_le _
  by_cases h : c = b
  · simp [piece,tail,h]
    field_simp
    exact_mod_cast he
  simp [piece,tail,h]

def Realizes (n L : ℕ) (e : ℝ) :=
  ∃ (m : ℕ) (p q : World n → ℝ), 0 < m ∧ Law p ∧ Law q ∧
    Capped m L p ∧ Capped m L q ∧ loss p q = e

theorem dyadic {k : ℕ} (hk : k < n) :
    Realizes n (2^k) (1 / (6*(2:ℝ)^k-3)) ∧
    ∀ e, Realizes n (2^k) e → 1 / (6*(2:ℝ)^k+6) ≤ e := by
  constructor
  · let i : Fin n := ⟨n-k-1,by omega⟩
    have hh : n - (i.val+1) = k := by dsimp [i]; omega
    rw [← hh]
    refine ⟨_,_,_,denom_pos _,tail_law i.isLt _,tail_law i.isLt _,piece_cap i false,
      piece_cap i true,?_⟩
    change 2 - saving (tariff n) (piece i false) (piece i true) = _
    rw [cut_exact,sub_sub_cancel,unit,denom_cast,one_div]
    congr 1
    ring
  rintro e ⟨m,p,q,hm,hp,hq,hc,hd,rfl⟩
  simpa using cap_loss hp hq hc hd hm (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)

theorem uniform_loss (hn : 0 < n) {s t : Finset (World n)} (hs : s.Nonempty)
    (ht : s.card = t.card) :
    saving (tariff n) (uniform s) (uniform t) ≤ 2 - 1/12 := by
  have hu (u : Finset (World n)) (h : u.Nonempty) : Capped u.card 1 (uniform u) := by
    refine ⟨Counts.of_uniform,fun x => ?_⟩
    have hh := congrFun (uniform_scale u h) x
    change (u.card : ℝ) * uniform u x = mark u x at hh
    rw [hh]
    unfold mark
    split <;> norm_num
  have he : t.Nonempty := card_pos.mp (ht ▸ card_pos.mpr hs)
  have hc := hu t he
  rw [← ht] at hc
  have hh := cap_loss (uniform_law hs) (uniform_law he) (hu s hs) hc
    (card_pos.mpr hs) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne')
  norm_num [loss] at hh
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
