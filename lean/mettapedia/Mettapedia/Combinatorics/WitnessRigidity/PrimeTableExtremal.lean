import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableMinimum

/-!
# Comparing the two optimal sizes, including the cost of the physical implementation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J Q : Type} [Fintype I] [Fintype J] {m n b : ℕ} {f : Test I} {g : Test J}

def Ratios (b : ℕ) : Set ℚ :=
  {r | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (p : Wiring I J) (g : Test J) (m n : ℕ),
      (Replication.aliases p univ).card ≤ b ∧ Minimum g n ∧
      Minimum (ResidualMemory.project p g) m ∧ r = (m:ℚ)/n}

def Doubled (b : ℕ) : Set ℚ :=
  {r | ∃ (I B Q : Type) (_ : Fintype I) (_ : Fintype B) (_ : Fintype Q)
    (e : B ↪ I) (M : Machine (I ⊕ B) Q) (m n : ℕ),
      Fintype.card B = b ∧ Free M ∧
      (∀ w l z, Halt M w M.start l z → Wiring.repeats ((double e).trace l) ≤ 1) ∧
      Minimum (Wins M) n ∧ Minimum (ResidualMemory.project (double e) (Wins M)) m ∧
      r = (m:ℚ)/n}

theorem subset (b : ℕ) : Doubled b ⊆ Ratios b := by
  rintro r ⟨I,B,Q,fi,fb,fq,e,M,m,n,hb,_,_,hg,hf,hr⟩
  exact ⟨I,I ⊕ B,fi,inferInstance,double e,Wins M,m,n,
    (count_copies e).trans_le hb.le,hg,hf,hr⟩

theorem upper (hb : 0 < b) (r : ℚ) (hr : r ∈ Ratios b) : r < 2^b := by
  obtain ⟨I,J,fi,fj,p,g,m,n,he,hg,hf,rfl⟩ := hr
  exact strict p hg hf he hb

theorem lower_ratios (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) :
    ∃ r ∈ Doubled b, ((s:ℚ)-1) * 2^b ≤ s*r := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  obtain ⟨I,Q,fi,fq,e,M,P,h⟩ := PrimeTable.sharp (Fin b) hs
  have hg : Admits (Wins M) (Fintype.card Q) := ⟨Q,fq,M,h.free,rfl,rfl⟩
  obtain ⟨n,hn,hc⟩ := admits_minimum hg
  obtain ⟨k,hk,_⟩ := hg.project (double e) h.aliases.le
  obtain ⟨m,hm,_⟩ := admits_minimum hk
  refine ⟨(m:ℚ)/n,⟨I,Fin b,Q,fi,inferInstance,fq,e,M,m,n,Fintype.card_fin _,h.free,
    fun w l z ht => (h.traces w l z ht).2,hn,hm,rfl⟩,?_⟩
  obtain ⟨T,ft,R,hf,he,rfl⟩ := hm.admits
  have ha := h.factor R (he.trans h.computes) hf
  rw [Fintype.card_fin] at ha
  have hh := (Nat.mul_le_mul_left ((s-1)*2^b) hc).trans ha
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hn.pos),← Nat.cast_one,← Nat.cast_sub hs]
  exact_mod_cast hh

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
