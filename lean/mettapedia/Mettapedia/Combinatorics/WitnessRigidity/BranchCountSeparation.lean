import Mettapedia.Combinatorics.WitnessRigidity.BranchCountTransfer

/-!
# A lower bound at every sufficiently large size for any supply of blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

universe u

variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

open Filter

theorem absorb {x : ℝ} (hd : 0 < d) (hx : 1 ≤ x) (lt : x^(2*d) < q)
    {l : ℕ} (hl : 0 < l) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, 0 < t ∧ d*(t*l) ≤ n/2 ∧ x^n ≤ q^(t*l) := by
  have pos : 0 < x := zero_lt_one.trans_le hx
  let D := 2*d*l
  have dp : 0 < D := by unfold D; positivity
  have high := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < q/(x^(2*d)) from (one_lt_div (by positivity)).mpr lt)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (high.eventually (eventually_ge_atTop (x^D)))
  filter_upwards [eventually_ge_atTop ((b+1)*D)] with n hn
  let t := n / D
  have size : t * D ≤ n := Nat.div_mul_le_self _ _
  have ge : b+1 ≤ t := (Nat.le_div_iff_mul_le dp).mpr hn
  have tpos : 0 < t := by omega
  have td : t ≤ t*l := Nat.le_mul_of_pos_right _ hl
  have eq : t*D = 2*(d*(t*l)) := by unfold D; ring
  have up : n < t*D + D := by
    have e := Nat.mod_add_div n D
    rw [Nat.mul_comm D] at e
    have := Nat.mod_lt n dp
    change n % D + t*D = n at e
    omega
  refine ⟨t,tpos,by omega,?_⟩
  have bound := hb (t*l) (by omega)
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,← pow_add,mul_assoc 2 d] at bound
  exact (pow_le_pow_right₀ hx (by omega)).trans bound

theorem Supply.separation {x : ℝ} (s : Supply d e a B γ C)
    (hd : 0 < d) (apos : 0 ≤ a) (ag : a < 3/2) (gpos : 0 ≤ γ) (g : γ < 1)
    (cq : 0 ≤ C) (hx : 1 ≤ x) (lt : x^(2*d) < (3/2)^e) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Graph, Fintype.card G.A = n/2 ∧
      Fintype.card G.B = n - n/2 ∧ Enough.{u} G (x^n) := by
  obtain ⟨q,lq,uq⟩ := exists_between lt
  obtain ⟨r,m,k,pos,test,balance⟩ := parameters (d := d) (B := B) (C := C) apos ag gpos g uq
  have hq : 0 ≤ q := (by positivity : 0 ≤ x^(2*d)).trans lq.le
  obtain ⟨l,hl,family⟩ := s (m+2*k)
  filter_upwards [absorb hd hx lq hl] with n hn
  obtain ⟨t,ht,size,cmp⟩ := hn
  obtain ⟨T⟩ := family t ht
  let i := n/2 - d*(t*l)
  let j := n - n/2 - d*(t*l)
  have good := T.finite_bound.{u} (by omega : m ≤ m+2*k) (by omega : 2*k ≤ m+2*k)
    pos test cq hq balance i j
  have sz := T.sizes i j
  refine ⟨T.graph i j,sz.1.trans (by unfold i; omega),sz.2.trans (by unfold j; omega),?_⟩
  intro K _
  exact ⟨(good K).1,(mul_le_mul_of_nonneg_left cmp (by positivity)).trans (good K).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
