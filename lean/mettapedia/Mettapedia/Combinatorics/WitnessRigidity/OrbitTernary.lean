import Mettapedia.Combinatorics.WitnessRigidity.OrbitTranslation

/-!
# The ternary legal image and the cost of a witness table

All sites and all output coordinates may interact. The measured
version charges only for the number of linear readings. The witness
table itself is an arbitrary function of those readings and the witness.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset Module Real Cross.Ternary

theorem integer {N m : ℕ} (a : 0 < N)
    (h : (2 - √2) * ((m:ℝ) * log 3) ≤ log N) : 3^(41*m) ≤ N^70 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have cut : (41:ℝ) ≤ 70 * (2 - √2) := by nlinarith
  have u := mul_le_mul_of_nonneg_right cut
    (mul_nonneg (Nat.cast_nonneg m) (log_nonneg (by norm_num : (1:ℝ) ≤ 3)))
  have v : (3:ℝ) ^ (41*m) ≤ (N:ℝ)^70 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    push_cast
    linarith
  exact_mod_cast v

theorem measured_pairs (m r s : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let G : Finset V := univ.filter (fun x => ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1))
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y)
      (M : V →ₗ[K] (Fin s → K)) (c : V),
      let P := fun x => b + L x + B x x
      let N := ((G.filter (fun x => M x = M c)).image P).card
      (∀ i, (c i).1 + (c i).2 ≠ 0) →
      (∀ x ∈ G, ∀ y ∉ G, M x = M c → M y = M c → P x ≠ P y) →
        (2 - √2) * (((m-s : ℕ) : ℝ) * log 3) ≤ log N ∧
        3^(41*(m-s)) ≤ N^70 ∧ (∀ k : ℕ, N ≤ 3^k → 41*(m-s) ≤ 70*k) := by
  intro K V Y G b L B M c P N g sep
  have e (x : V) : x ∈ G ↔ legal x := by simp [G,legal]
  have p : OnSlice b L B M c :=
    fun x i y j => sep _ ((e x).mpr i) _ (mt (e y).mp j)
  have u := on_slice p g (G.filter fun x => M x = M c)
    (fun x i j => mem_filter.mpr ⟨(e x).mpr i,j⟩)
  have w : finrank F M.range ≤ s := (Submodule.finrank_le M.range).trans_eq
    (by rw [finrank_pi,Fintype.card_fin])
  rw [Fintype.card_fin] at u
  have h : (2 - √2) * (((m-s : ℕ) : ℝ) * log 3) ≤ log N :=
    le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left w m))
        (log_nonneg (by norm_num))) slope) u
  have l : legal c := by
    intro i
    exact (by decide : ∀ a : F × F, a.1 + a.2 ≠ 0 → a ≠ (1,2) ∧ a ≠ (2,1)) _ (g i)
  have a : 0 < N :=
    card_pos.mpr ⟨P c,mem_image_of_mem _ (mem_filter.mpr ⟨(e c).mpr l,rfl⟩)⟩
  have v := integer a h
  refine ⟨h,v,fun k t => ?_⟩
  have z := v.trans (Nat.pow_le_pow_left t 70)
  rw [← pow_mul,mul_comm k 70] at z
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp z

theorem ternary (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        let N := Set.ncard (P '' good)
        (2 - √2) * (m * log 3) ≤ log N ∧ 3^(41*m) ≤ N^70 := by
  intro K V Y good b L B P sep N
  let G : Finset V := univ.filter (fun x => ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1))
  have ok (x : V) : x ∈ G ↔ x ∈ good := by simp [G,good]
  have t := measured_pairs m r 0 b L B 0 (fun _ => (0,1))
    (by simp) (fun x i y j _ _ => sep _ ((ok x).mp i) _ (mt (ok y).mpr j))
  have eq : N = #(G.image P) := by
    classical
    unfold N
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_image,
      show good.toFinset = G by ext x; exact Set.mem_toFinset.trans (ok x).symm]
  rw [eq]
  simpa only [LinearMap.zero_apply,filter_true,Nat.sub_zero] using And.intro t.1 t.2.1

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
