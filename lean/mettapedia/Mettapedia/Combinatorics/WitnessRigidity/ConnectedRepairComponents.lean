import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairRecovery

/-!
# Many pairwise disconnected retained pairs coexist with a successful endpoint history
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


variable {s t : Finset ℕ}

theorem admissible (hk : 0 < k) (hs : s ∈ choices n r) : Allowed n k r (pattern s) :=
  ⟨capacity _ hk,(fee hs).le⟩

theorem many (hn : 2 ≤ n) (hk : 0 < k) (hb : B < 12) (r : ℕ) :
    ∃ (S : Finset (Finset ℕ)) (p : Finset ℕ → DiagonalRepair.State n),
      S.card = (n-2).choose r ∧
      (∀ s ∈ S, Legal k r (p s)) ∧
      ∀ s ∈ S, ∀ t ∈ S, Reach k r B (p s) (p t) → s = t := by
  refine ⟨choices n r,fun s => realize n k (pattern s),count n r,
    fun _ hs => legal hk (admissible hk hs),?_⟩
  intro s hs t ht h
  exact different hn hs ht (project_path hk hb (admissible hk hs) (admissible hk ht) h)

theorem gap (hn : 6 ≤ n) (hk : 0 < k) (hb : 6 ≤ B) (hu : B < 12) :
    Can n k B (radius n+1) (ticks n k) ∧ ¬ Recovery n k (radius n+1) B ∧
      Recovery n k (n-1) B := by
  have hh : 2 ≤ n := by omega
  rw [dynamic_iff hh hk hu,recovery_iff hh hk hb hu,recovery_iff hh hk hb hu]
  unfold allowance radius
  omega


theorem stationary (hb : B < 6) (h : Reach k r B u v) :
    extract (entries n*k) u 0 = extract (entries n*k) v 0 := by
  have he {u v : DiagonalRepair.State n} (h : Edit k r B u v) :
      extract (entries n*k) u 0 = extract (entries n*k) v 0 := by
    let x := extract (entries n*k) u
    let y := extract (entries n*k) v
    have hc : (6:ℝ) * distance₁ n x y < 6 :=
      ((cost_bound h.1.1.readout h.2.1.1.readout).trans h.2.2).trans_lt (by exact_mod_cast hb)
    have ht : (distance₁ n x y:ℝ) < 1 := by linarith
    have hu : distance₁ n x y < 1 := by exact_mod_cast ht
    have hh : (y 0 - x 0).natAbs ≤ distance₁ n x y :=
      single_le_sum (f := fun z : Level n => (y z.val - x z.val).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ 0)
    change x 0 = y 0
    omega
  induction h with
  | single h => exact he h
  | tail _ h ih => exact ih.trans (he h)

theorem local_iff (hn : 2 ≤ n) (hk : 0 < k) (hb : B < 12) :
    Recovery n k r B ↔ 6 ≤ B ∧ allowance n ≤ r := by
  refine ⟨fun h => ⟨?_,necessary hn hk hb h⟩,fun h => sufficient hn hk h.1 h.2⟩
  by_contra! hh
  have he := stationary hh (h _ _ (legal hk (bottom n k r)) (legal hk (top n r hk)))
  rw [readable (reads n hk _) _ (Nat.zero_le _),readable (reads n hk _) _ (Nat.zero_le _)] at he
  simp [PathRepair.finish] at he

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
