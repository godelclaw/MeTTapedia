import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankCluster

/-!
# Controlling both tails of a family of tuple tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset
open scoped Classical

noncomputable section

variable {U : Type*} [Fintype U] {m h r : ℕ}

def group (m : ℕ) := 8*2^m/m
def width (m : ℕ) := 4*group m
def slots (m h : ℕ) := 256^h * (8*2^m)
def threshold (r : ℕ) := 256 * 2^r

abbrev Column (U : Type*) (m h : ℕ) := Fin (slots m h) → Fin h → U
abbrev Bank (U : Type*) (m h : ℕ) := Fin (width m) → Column U m h

def rejects (m h : ℕ) (D : Finset U) :=
  touches (A := Fin (slots m h)) (faces h D)

theorem mem_rejects {D : Finset U} {f : Column U m h} :
    f ∈ rejects m h D ↔ ∃ j, ∀ i, f j i ∈ D := by
  simp [rejects,mem_touches,Fintype.mem_piFinset,faces]

def escapes (m h : ℕ) (D : Finset U) :=
  univ.filter (fun f : Bank U m h => ∃ i, f i ∉ rejects m h D)

theorem dense (D : Finset U) (m h : ℕ) (hd : Fintype.card U ≤ 256*D.card) :
    2^(8*2^m) * (escapes m h D).card ≤ width m * Fintype.card (Bank U m h) := by
  let T := misses (A := Fin (slots m h)) (faces h D)
  have he : escapes m h D = touches (A := Fin (width m)) T := by
    ext f
    simp [escapes,rejects,T,mem_touches,mem_misses]
  have hw : 2^(8*2^m) * T.card ≤ Fintype.card (Column U m h) :=
    miss_all (m := 256^h) (b := 8*2^m) (faces h D) (by positivity) (face_fraction D h 256 hd)
  rw [he]
  simpa only [Fintype.card_fin] using on_any (A := Fin (width m)) T hw

theorem rare (D : Finset U) (hm : 3 ≤ m) (hh : 2*m ≤ r*h)
    (hd : threshold r * D.card ≤ Fintype.card U) :
    2^(m-3) * (rejects m h D).card ≤ Fintype.card (Column U m h) := by
  have hs : slots m h * 2^(m-3) ≤ (threshold r)^h := by
    rw [slots,threshold,mul_pow,← pow_mul,mul_assoc]
    apply Nat.mul_le_mul_left
    change 2^3 * 2^m * 2^(m-3) ≤ (2:ℕ)^(r*h)
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := on_any (A := Fin (slots m h)) (faces h D)
    (face_scale D h (threshold r) hd)
  rw [Fintype.card_fin] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < slots m h by unfold slots; positivity)
  rw [← mul_assoc]
  unfold rejects Column
  exact (Nat.mul_le_mul_right _ hs).trans he

theorem sparse (D : Finset U) (hm : 3 ≤ m) (hh : 2*m ≤ r*h)
    (hd : threshold r * D.card ≤ Fintype.card U) :
    2^((m-3)*group m) *
      (cluster (A := Fin (width m)) (group m) (rejects m h D)).card ≤
        2^width m * Fintype.card (Bank U m h) := by
  simpa only [Fintype.card_fin,← pow_mul] using
    cluster_bound (A := Fin (width m)) (group m) _ (rare D hm hh hd)

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
