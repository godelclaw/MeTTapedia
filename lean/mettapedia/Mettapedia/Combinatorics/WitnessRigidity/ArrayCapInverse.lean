import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapUniversal

/-!
# Exact worst extension for every row budget above an intrinsic threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


def AllFit (m u r : ℕ) :=
  ∀ (I : Type) [Fintype I] (V : Finset (Finset I)), 2 ≤ Fintype.card I →
    V.card = m → Recognizes V u → Fits V u r

def gap (k : ℕ) := (k+1+2)*(k+1)

def Ready (k m : ℕ) := Dense k m (largest m k-gap k)

theorem Ready.large (h : Ready k m) (hk : 2 ≤ k) :
    3*(k+1) ≤ largest m k := by
  apply le_trans _ (h.1.trans (Nat.sub_le ..))
  calc
    _ ≤ 4*k*k*(k+1) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

theorem upper (h : Ready k m) (hk : 2 ≤ k) (hh : largest m k ≤ r*(k+1))
    [Fintype I] (hn : 2 ≤ Fintype.card I) (hm : V.card ≤ m)
    (hv : Recognizes V (k+1)) : Fits V (k+1) r := by
  have hr := le_of_mul_le_mul_right ((h.large hk).trans hh) (Nat.succ_pos k)
  rcases le_total ((sources V).card+gap k) (largest m k) with hc|hc
  · exact coarse hv hn (Nat.succ_pos k) (hc.trans hh)
  have hd := Dense.mono h hm (show largest m k-gap k ≤ (sources V).card by omega)
  exact (tight hv hk hn hr hd).mpr ((sources_le hv hm).trans hh)

theorem worst (h : Ready k m) (hk : 2 ≤ k) :
    ∃ (I : Type) (_ : Fintype I) (V : Finset (Finset I)),
      Fintype.card I = largest m k+1 ∧ V.card = m ∧ Recognizes V (k+1) ∧
        ∀ r, Fits V (k+1) r ↔ largest m k ≤ r*(k+1) := by
  have := h.large hk
  obtain ⟨I,_,V,he,hv,hm⟩ := padded hk (by omega : 2 ≤ largest m k)
  have hn : 0 < Fintype.card I := by omega
  have := Fintype.card_pos_iff.mp hn
  have hd : Dense k V.card (Fintype.card I) := Dense.mono h hm.le (by omega)
  have ha := aug_recognizes hv (no_universal hv hk hd)
  have hI : Fintype.card (Option I) = largest m k+1 := by simp [he]
  have hc := (aug_card V).trans hm
  refine ⟨Option I,inferInstance,_,hI,hc,ha,fun r => ⟨fun hh => ?_,fun hh => ?_⟩⟩
  · rw [← he]
    exact aug_bound hh
  exact upper h hk hh (by omega) hc.le ha

theorem exact_inverse (h : Ready k m) (hk : 2 ≤ k) (r : ℕ) :
    AllFit m (k+1) r ↔ largest m k ≤ r*(k+1) := by
  constructor
  · intro hh
    obtain ⟨I,_,V,he,hm,hv,hb⟩ := worst h hk
    have := h.large hk
    exact (hb r).mp (hh I V (by omega) hm hv)
  exact fun hh _ _ _ hn hm => upper h hk hh hn hm.le

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
