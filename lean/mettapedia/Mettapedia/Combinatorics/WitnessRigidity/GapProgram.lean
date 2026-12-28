import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramLower
import Mettapedia.Combinatorics.WitnessRigidity.GapCover

/-!
# Exponential size for separating independent sets from words with many conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

noncomputable section

variable {I Q C : Type*} [Fintype I] [Fintype Q] [Fintype C]
variable {G : I → I → Prop} {M : Machine I Q}
variable {side : I → Bool} {paint : I × I → C} {b k ℓ g n D r : ℕ}

def SoundUpTo (G : I → I → Prop) (g : ℕ) (M : Machine I Q) :=
  ∀ x t, accept M (run M x M.start t) → (conflicts G x).card ≤ g

def gapDenominator (D : ℕ) := 8*D*D + 10000

def exponent (b k : ℕ) := 100000 * (48 * (b+2) * k)

theorem margin (hd : 0 < D) (hn : D ≤ n) (b : ℕ) :
    Margin n (n / gapDenominator D) D (n / D) (exponent b (n / D)) := by
  let k := n / D
  let g := n / gapDenominator D
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have he : gapDenominator D * g ≤ n := Nat.mul_div_le _ _
  unfold gapDenominator at he
  rw [add_mul] at he
  have hr : 8*D*g ≤ k := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [show 8*D*g*D = 8*D*D*g by ring]
    omega
  have hu : g ≤ k := (Nat.le_mul_of_pos_left g (by positivity : 0 < 8*D)).trans hr
  have hv : 100000*(2*k*48) ≤ exponent b k := by
    unfold exponent
    apply Nat.mul_le_mul_left
    rw [show 2*k*48 = 96*k by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨hd,?_,hr,?_,?_,hv⟩
  · have hh : n < (k+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
    exact hh.le.trans ((Nat.mul_le_mul_right D (show k+1 ≤ 2*k by omega)).trans_eq (by ring))
  · change 10000*g ≤ _
    omega
  · change 1200000*g ≤ exponent b k
    omega

omit [Fintype Q] in
theorem SoundUpTo.segment_allows (hg : SoundUpTo G g M)
    (hb : 0 < b) (σ : Fin (b+1) → Q) : Allows G g (segment M r σ) := by
  intro x hx
  have he := (hx ⟨0,hb⟩).2.1
  rw [agrees_boundaries hx hb] at he
  exact hg x (b*r) he

variable [Nonempty I]

theorem finite (h : Host G side paint r) (hg : SoundUpTo G g M)
    (ha : AcceptsWithin G M (Fintype.card I / 10000))
    (hb : 0 < b) (hr : 2 * Fintype.card I ≤ b*r)
    (s : Margin (Fintype.card I) g D k (exponent b k))
    (hl : (2 + Fintype.card C) * b ^ 2 * (2*exponent b k) ≤ Fintype.card I) :
    2^(48 * (b+2) * k) ≤ (Fintype.card Q ^ (b+1) * scale (Fintype.card I) b (Fintype.card C))^48 := by
  have he := s.cover h (blocks := segment M r) (hg.segment_allows hb)
    (fun _ => segment_budget ha hr) (by simpa using hl)
  rw [program_cost] at he
  have hh := (SkipProgram.power (48 * (b+2) * k)).trans he
  exact_mod_cast hh

def divisor (b c : ℕ) := denominator b (2+2*c)

theorem divisor_pos (hb : 0 < b) (c : ℕ) : 0 < divisor b c := by
  unfold divisor denominator
  positivity

theorem lower (h : Host G side paint r)
    (hg : SoundUpTo G (Fintype.card I / gapDenominator (divisor b (Fintype.card C))) M)
    (ha : AcceptsWithin G M (Fintype.card I / 10000))
    (hb : 0 < b) (hr : 2 * Fintype.card I ≤ b*r)
    (hn : threshold b (2+2*Fintype.card C) ≤ Fintype.card I) :
    2^(Fintype.card I / divisor b (Fintype.card C)) ≤ Fintype.card Q := by
  let c := Fintype.card C
  let D := divisor b c
  let k := Fintype.card I / D
  have hd : D ≤ Fintype.card I :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left Nat.one_pos _)) hn
  have hl : (2+c)*b^2*(2*exponent b k) ≤ Fintype.card I := by
    rw [show (2+c)*b^2*(2*exponent b k) = D*k by unfold D divisor denominator exponent;ring]
    exact Nat.mul_div_le _ _
  apply remove_overhead hb hn
  refine le_trans (finite h hg ha hb hr (margin (divisor_pos hb c) hd b) hl) ?_
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  unfold scale
  gcongr
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
