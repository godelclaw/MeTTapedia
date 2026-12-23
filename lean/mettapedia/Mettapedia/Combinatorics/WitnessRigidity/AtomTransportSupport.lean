import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportStability

/-!
# Logarithmically many layers are necessary and sufficient near the maximum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {n k : ℕ} {p q : World n → ℝ}

theorem pointwise {X : Type*} [Fintype X] {u v : X → ℝ}
    (hu : Law u) (hv : Law v) (x : X) : 2 * (v x - u x) ≤ distance u v := by
  have he (z) (_ : z ∈ univ) : 0 ≤ |u z - v z| - (u z - v z) :=
    sub_nonneg.mpr (le_abs_self _)
  have hh := single_le_sum he (mem_univ x)
  rw [sum_sub_distrib,sum_sub_distrib,hu.total,hv.total] at hh
  unfold distance
  linarith [neg_le_abs (u x - v x)]

def top (hk : k ≤ n) (b : Bool) (z : Level k × Fin 3) : World n :=
  (⟨n-z.1.val,by omega⟩,b,z.2)

theorem top_inj (hk : k ≤ n) (b : Bool) : Function.Injective (top hk b) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  simp only [top,Prod.mk.injEq,Fin.mk.injEq] at he
  exact Prod.ext (show i = j from Fin.ext (by omega)) he.2.2

theorem top_mass (hk : k ≤ n) (b : Bool) (z : Level k × Fin 3) :
    1 < 6 * (2:ℝ)^k * pop n b (top hk b z) := by
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos _
  simp only [pop,top,ramp,ite_true,← div_eq_mul_inv]
  rw [← mul_div_assoc,lt_div_iff₀ hn,one_mul,denom_cast,mul_assoc,← pow_add,pow_succ]
  have hh : (2:ℝ)^n ≤ 2^(k+(n-z.1.val)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem required (hp : Law p) (hq : Law q) (hk : k ≤ n)
    (he : 72 * (2:ℝ)^k * loss p q ≤ 1) :
    3 * (k+1) ≤ min (live p).card (live q).card := by
  obtain ⟨b,hb⟩ := stability hp hq
  have step {u : World n → ℝ} (hu : Law u) (c : Bool)
      (hc : distance u (pop n c) ≤ 24 * loss p q) :
      3 * (k+1) ≤ (live u).card := by
    have hh : univ.image (top hk c) ⊆ live u := by
      apply image_subset_iff.mpr
      intro z _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hl := (pointwise hu (pop_law n c) (top hk c z)).trans hc
      have hm := top_mass hk c z
      by_contra! h
      have hp' : pop n c (top hk c z) ≤ 12 * loss p q := by linarith
      linarith [mul_le_mul_of_nonneg_left hp' (show (0:ℝ) ≤ 6*2^k by positivity)]
    simpa [card_image_of_injective _ (top_inj hk c),Level,Nat.mul_comm] using card_le_card hh
  have nn (u v : World n → ℝ) : 0 ≤ distance u v := sum_nonneg fun _ _ => abs_nonneg _
  exact le_min (step hp b (by linarith [nn q (pop n (!b))]))
    (step hq (!b) (by linarith [nn p (pop n b)]))


theorem piece_size (i : Fin n) (b : Bool) :
    (live (piece i b)).card = 3 * (n - i.val) := by
  let k := n-(i.val+1)
  have hk : k ≤ n := Nat.sub_le _ _
  have hn : (0:ℝ) < denom k := by exact_mod_cast denom_pos _
  have he : live (piece i b) = univ.image (top hk b) := by
    ext ⟨l,c,x⟩
    rw [live,mem_filter,mem_image]
    simp only [mem_univ,true_and,piece,tail]
    constructor
    · intro h
      have hh : c = b := by by_contra hb; simp [hb] at h
      have hl : i.val + 1 ≤ l.val := by by_contra hl; simp [freq,hl] at h
      subst c
      refine ⟨(⟨n-l.val,by dsimp [k]; omega⟩,x),?_⟩
      exact Prod.ext (show (⟨n-(n-l.val),by omega⟩ : Level n) = l from Fin.ext (by change n - (n - l.val) = l.val; omega)) rfl
    rintro ⟨⟨j,y⟩,hh⟩
    simp only [top,Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl⟩ := hh
    have hu : i.val+1 ≤ n - j.val := by dsimp [k] at j; omega
    change 0 < (if b = b then (freq (i.val+1) (n-j.val) : ℝ) * (denom k : ℝ)⁻¹ else 0)
    rw [freq,ite_eq_left hu,ite_eq_left rfl]
    positivity
  rw [he,card_image_of_injective _ (top_inj hk b),card_univ,Fintype.card_prod]
  simp [Level,k]
  omega

theorem sufficient (hk : k < n) :
    ∃ p q : World n → ℝ, Law p ∧ Law q ∧ (live p).card = 3*(k+1) ∧
      (live q).card = 3*(k+1) ∧ loss p q = 1 / denom k := by
  let i : Fin n := ⟨n-k-1,by omega⟩
  have he : n - (i.val+1) = k := by dsimp [i]; omega
  have hv : n - i.val = k+1 := by dsimp [i]; omega
  refine ⟨piece i false,piece i true,tail_law i.isLt _,tail_law i.isLt _,?_,?_,?_⟩
  · rw [piece_size,hv]
  · rw [piece_size,hv]
  rw [loss,cut_exact,sub_sub_cancel,unit,he,one_div]

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
