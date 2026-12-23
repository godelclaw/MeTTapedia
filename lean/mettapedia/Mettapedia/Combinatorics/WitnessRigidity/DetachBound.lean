import Mettapedia.Combinatorics.WitnessRigidity.DetachDerivative
import Mettapedia.Combinatorics.WitnessRigidity.OrbitTernary

/-!
# A residual bound and a sufficient condition for the sharp count

Each removed flat site contributes one extra bit. Thirteen remaining
sites per extra bit suffice, by the unconditional bound on the shorter
separator. The arithmetic comparison below can be used without rounding
to this ratio.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}
variable [Fintype I]

open Real Finset

omit [DecidableEq I] in
theorem basic (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    let N := (eval d L B '' {x | legal x}).ncard
    (2 - √2) * (Fintype.card I * log 3) ≤ log N ∧ 3^(41*Fintype.card I) ≤ N^70 := by
  intro N
  let G := univ.filter (fun x : Word I => legal x)
  let c : Word I := fun _ => (0,1)
  have g : signs c := by intro i; simp [c]
  have p : Orbit.OnSlice d L B (0 : Word I →ₗ[F] F) c :=
    fun x a y b _ _ => sep x a y b
  have t := Orbit.on_slice p g G (fun x a _ => mem_filter.mpr ⟨mem_univ _,a⟩)
  have e : N = #(G.image (eval d L B)) := by
    unfold N
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_image]
    congr 2
    ext x
    simp [G]
  rw [e]
  have j : 0 < #(G.image (eval d L B)) := by
    have l : legal c := by intro i; change ((0,1) : F × F) ≠ _ ∧ ((0,1) : F × F) ≠ _; decide
    exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,l⟩)⟩
  have e0 : finrank F (LinearMap.range (0 : Word I →ₗ[F] F)) = 0 := by simp
  rw [e0,Nat.sub_zero] at t
  exact ⟨t,Orbit.integer j t⟩

theorem residual (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (S : Finset I) :
    let n := Fintype.card I - S.card
    let R := (values d L B S).ncard
    (2 - √2) * (n * log 3) ≤ log R ∧ 3^(41*n) ≤ R^70 := by
  simpa only [short_values,size] using basic (short_sep sep S)

theorem arithmetic {n r h : ℕ} (a : 3^(41*n) ≤ r^70)
    (b : 2^(70*n) ≤ 2^(70*h) * 3^(41*n)) : 2^n ≤ 2^h * r := by
  apply (Nat.pow_le_pow_iff_left (by decide : 70 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm n,mul_comm h]
  exact b.trans (Nat.mul_le_mul_left _ a)

set_option exponentiation.threshold 1000 in
theorem thirteen {n h : ℕ} (k : n ≤ 13*h) :
    2^(70*n) ≤ 2^(70*h) * 3^(41*n) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  have b : 2^(12*70) ≤ (3:ℕ)^(13*41) := by decide
  have t := Nat.pow_le_pow_left b n
  rw [← pow_mul,← pow_mul] at t
  rw [show 70*n*13 = 70*n + 12*70*n by omega,pow_add,
    show 41*n*13 = 13*41*n by omega]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) t

theorem sharp (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (S : Finset I) (q : ∀ i ∈ S, quietAt L B i)
    (k : Fintype.card I - S.card ≤ 13 * (flats B S).card) :
    2^Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard := by
  have u := arithmetic (residual sep S).2 (thirteen k)
  rw [many sep S q,pow_add,mul_assoc]
  exact le_trans (le_of_eq (by rw [← pow_add,Nat.add_sub_of_le (card_le_univ S)]))
    (Nat.mul_le_mul_left (2 ^ S.card) u)

end Mettapedia.Combinatorics.WitnessRigidity.Detach
