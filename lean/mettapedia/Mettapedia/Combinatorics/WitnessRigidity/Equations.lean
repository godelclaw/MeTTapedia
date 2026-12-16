import Mettapedia.Combinatorics.WitnessRigidity.Inverse
import Mettapedia.Combinatorics.WitnessRigidity.Transport

/-!
# Compiling Boolean relations into ternary equations

A row budget counts simultaneous affine equalities on the original
coordinates. No auxiliary variables are allowed. The basic compression
step uses one equation to equate two Boolean literals to a common bit.
It also pins two literals at once when the common bit is constant.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} {P Q : Finset ι → Prop} {r s : ℕ} {f g : Finset ι → F}

theorem LinearForm.add {K : Type*} [Field K] {u v : Finset ι → K}
    (hu : LinearForm u) (hv : LinearForm v) : LinearForm (fun x => u x + v x) := by
  obtain ⟨a,b,h⟩ := hu
  obtain ⟨c,d,k⟩ := hv
  exact ⟨a+c,fun i => b i + d i,by intro x; dsimp; rw [h,k,sum_add_distrib]; ring⟩

theorem LinearForm.sum {K : Type*} [Field K] {u : J → Finset ι → K} {U : Finset J}
    (h : ∀ i ∈ U, LinearForm (u i)) : LinearForm (fun x => ∑ i ∈ U, u i x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa only [sum_empty] using (LinearForm.const (ι := ι) (0:K))
  | @insert j S hj ih =>
    simp_rw [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

def Rows (P : Finset ι → Prop) (r : ℕ) : Prop :=
  ∃ E : Fin r → Finset ι → F, (∀ i, LinearForm (E i)) ∧ ∀ x, P x ↔ ∀ i, E i x = 0

theorem Rows.congr (h : Rows P r) (e : ∀ x, P x ↔ Q x) : Rows Q r := by
  rwa [← funext (fun x => propext (e x))]

theorem Rows.empty (r : ℕ) : Rows (ι := ι) (fun _ => True) r :=
  ⟨fun _ _ => 0,fun _ => LinearForm.const _,by simp⟩

theorem LinearForm.row (h : LinearForm f) : Rows (fun x => f x = 0) 1 :=
  ⟨fun _ => f,fun _ => h, by simp⟩

theorem Rows.and (h : Rows P r) (k : Rows Q s) : Rows (fun x => P x ∧ Q x) (r+s) := by
  obtain ⟨E,hE,hp⟩ := h
  obtain ⟨D,hD,hq⟩ := k
  refine ⟨Fin.append E D, ?_, ?_⟩
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left,Fin.append_right] using And.intro hE hD
  · intro x
    rw [Fin.forall_fin_add]
    simp only [hp,hq,Fin.append_left,Fin.append_right]

theorem Rows.mono (h : Rows P r) (hs : r ≤ s) : Rows P s := by
  have he := (h.and (Rows.empty (s-r))).congr (Q := P) (fun _ => by simp)
  rwa [Nat.add_sub_of_le hs] at he

theorem Rows.all {U : Finset J} {R : J → Finset ι → Prop} {c : J → ℕ}
    (h : ∀ j ∈ U, Rows (R j) (c j)) :
    Rows (fun x => ∀ j ∈ U, R j x) (∑ j ∈ U, c j) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (Rows.empty (ι := ι) 0)
  | @insert j U hj ih =>
    rw [sum_insert hj]
    apply ((h j (mem_insert_self ..)).and (ih (fun i hi => h i (mem_insert_of_mem hi)))).congr
    simp

theorem Rows.system_iff :
    Rows P r ↔ ∃ (a : Fin r → ι → F) (b : Fin r → F), ∀ x, P x ↔ system a b x ≠ 0 := by
  constructor
  · rintro ⟨E,hE,h⟩
    unfold LinearForm at hE
    choose b a e using hE
    refine ⟨a,fun i => -b i,?_⟩
    intro x
    simp only [h,e,system,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
    exact forall_congr' fun i => add_eq_zero_iff_neg_eq.trans eq_comm
  · rintro ⟨a,b,h⟩
    refine ⟨fun i x => (∑ j ∈ x, a i j) - b i,fun i =>
      ⟨-b i,a i, fun _ => sub_eq_neg_add _ _⟩,?_⟩
    intro x
    simp [h,system,sub_eq_zero]

theorem Indicator.system_iff (hf : Indicator f) :
    Rows (fun x => f x ≠ 0) r ↔ ∃ (a : Fin r → ι → F) (b : Fin r → F), f = system a b := by
  rw [Rows.system_iff]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    funext x
    specialize h x
    rcases hf x with e|e <;> unfold system at * <;> split at * <;> simp_all
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,fun _ => Iff.rfl⟩

theorem Rows.degree [Fintype ι] [DecidableEq ι] (h : Rows (fun x => f x ≠ 0) r)
    (hf : Indicator f) : DegreeLE f (2*r) := by
  obtain ⟨a,b,rfl⟩ := hf.system_iff.mp h
  simpa using system_degree a b

private theorem pair_zero :
    ∀ a b t : F, a ≠ 2 → b ≠ 2 → t ≠ 2 →
      ((a - t) + (b - t) = 0 ↔ a = t ∧ b = t) := by decide

/-- Pin or copy any number of literals at the rate of two per equation. -/
theorem Rows.same (S : Finset J) (u : J → Finset ι → F) (t : Finset ι → F)
    (hu : ∀ i, LinearForm (u i)) (ht : LinearForm t)
    (bu : ∀ i x, u i x ≠ 2) (bt : ∀ x, t x ≠ 2) :
    Rows (fun x => ∀ j ∈ S, u j x = t x) ((S.card + 1)/2) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simpa using (Rows.empty (ι := ι) 0)
    rcases (S.erase a).eq_empty_or_nonempty with h|⟨b,hb⟩
    · rw [← insert_erase ha,h,insert_empty_eq,card_singleton]
      exact ((hu a).sub ht).row.congr (by simp [sub_eq_zero])
    let T := (S.erase a).erase b
    have H := ih T ((erase_ssubset hb).trans (erase_ssubset ha))
    have hr : (S.card+1)/2 = 1 + (T.card+1)/2 := by
      have := card_pos.mpr (show (S.erase a).Nonempty from ⟨b,hb⟩)
      simp only [T,card_erase_of_mem hb,card_erase_of_mem ha] at *
      omega
    rw [hr]
    apply ((((hu a).sub ht).add ((hu b).sub ht)).row.and H).congr
    intro x
    have e : S = insert a (insert b T) := by rw [show insert b T = _ from insert_erase hb,insert_erase ha]
    rw [pair_zero _ _ _ (bu a x) (bu b x) (bt x)]
    conv_rhs => rw [e]
    simp [and_assoc]

end Mettapedia.Combinatorics.WitnessRigidity
