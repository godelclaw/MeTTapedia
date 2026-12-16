import Mettapedia.Combinatorics.WitnessRigidity.NormalForm

/-!
# Changing fields without changing the support

Low-degree support representability in the strict band is invariant
among all fields of characteristic three. It is also invariant among
all fields of characteristic zero and those of characteristic at least
five, even across characteristics.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}

variable {E : Type*} [Field E] [DecidableEq E]

omit [Fintype ι] [DecidableEq ι] [DecidableEq E] [DecidableEq K] in
theorem Wiring.change (w : Wiring K S C) (h : (3:K) = 0 → (3:E) = 0) : Wiring E S C := by
  refine ⟨fun i => ?_,w.direct⟩
  have hv := w.valid i
  revert hv
  cases (C i).column <;> first | exact fun a => a | exact h

omit [Fintype ι] [DecidableEq ι] [DecidableEq E] [DecidableEq K] in
theorem LayerCode.change (w : LayerCode K S L C)
    (ht : (2:E) ≠ 0) (h : (3:K) = 0 ↔ (3:E) = 0) : LayerCode E S L C :=
  ⟨w.toWiring.change h.mp,w.subset,w.lo,ht,fun hn => w.central (mt h.mp hn)⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq E] [DecidableEq K] in
private theorem mod_three (hp : (3:K) = 0) (a b : ℕ) :
    (a:K) = (b:K) ↔ a%3 = b%3 := by
  have he (n : ℕ) : (n:K) = ((n%3:ℕ):K) := by
    have := congrArg (fun m : ℕ => (m:K)) (Nat.mod_add_div n 3)
    simpa [hp] using this.symm
  have hn : (2:K) ≠ 0 := fun h => one_ne_zero (show (1:K) = 0 by linear_combination hp - h)
  have ho : (2:K) ≠ 1 := fun h => one_ne_zero (show (1:K) = 0 by linear_combination h)
  rw [he a,he b]
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  have hb := Nat.mod_lt b (by decide : 0 < 3)
  generalize a%3 = u at *
  generalize b%3 = v at *
  rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    simp [hn,ho,Ne.symm ho,Ne.symm hn]

omit [Fintype ι] [DecidableEq E] [DecidableEq K] in
theorem LayerCode.zero_iff (w : LayerCode K S L C)
    (ht : (2:E) ≠ 0) (h : (3:K) = 0 ↔ (3:E) = 0) (z : Finset ι) :
    L.score K z = 0 ↔ L.score E z = 0 := by
  by_cases hp : (3:K) = 0
  · rw [Layer.score,Layer.score,sub_eq_zero,sub_eq_zero,mod_three hp,mod_three (h.mp hp)]
  · rw [(w.central hp).zero_iff w.two hp,(w.central hp).zero_iff ht (mt h.mpr hp)]

omit [Fintype ι] [DecidableEq E] [DecidableEq K] in
private theorem residue_eq (L : Layer ι) (D : Type*) [Field D] (z : Finset ι) (n : ℕ) :
    L.score D z - 1 = n ↔ (L.count z:D) = ((L.level + (n+1):ℕ):D) := by
  simp only [Layer.score,Nat.cast_add,Nat.cast_one]
  constructor <;> intro he <;> linear_combination he

omit [Fintype ι] [DecidableEq E] [DecidableEq K] in
theorem Output.read_iff {w : Output ι} (hw : Column.valid K S w.column)
    (h : (3:K) = 0 → (3:E) = 0) :
    w.value L K z = 1 ↔ w.value L E z = 1 := by
  rcases w with ⟨u,b⟩
  cases u with
  | pin => cases b <;> simp [Output.value,Column.value]
  | input i => cases b <;> by_cases hi : i ∈ z <;> simp [Output.value,Column.value,WitnessRigidity.bit,hi]
  | residue =>
    change (3:K) = 0 at hw
    have eq (n : ℕ) :
        L.score K z - 1 = n ↔ L.score E z - 1 = n := by
      rw [residue_eq,residue_eq,mod_three hw,mod_three (h hw)]
    cases b
    · simpa [Output.value,Column.value] using eq 1
    · simpa [Output.value,Column.value] using eq 0

theorem Wiring.out_change (w : Wiring K S C) (h : (3:K) = 0 → (3:E) = 0) (z : Finset ι) :
    L.out K C z = L.out E C z := by
  ext i
  simp only [Layer.out,mem_filter,mem_univ,true_and]
  exact Output.read_iff (w.valid i) h

theorem LayerCode.hits_eq (w : LayerCode K S L C)
    (ht : (2:E) ≠ 0) (h : (3:K) = 0 ↔ (3:E) = 0) :
    hits (L.table K S C) = hits (L.table E S C) := by
  ext x
  rw [w.toWiring.hit,(w.change ht h).toWiring.hit]
  simp only [ne_eq,w.zero_iff ht h,w.toWiring.out_change h.mp]

def Realizable (K : Type*) [Field K] [DecidableEq K] (d : ℕ) (A : Finset (Finset ι)) : Prop :=
  ∃ f : Finset ι → K, DegreeLE f d ∧ hits f = A

variable {A : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem hits_twist (f : Finset ι → K) : hits (twist f) = hits f := by
  ext; simp [mem_hits,twist]

theorem realizable_order (hn : Fintype.card ι = d+m) :
    Realizable K d A ↔ ∃ f : Finset ι → K, Vanishes f m ∧ hits f = A := by
  constructor
  · rintro ⟨f,h,e⟩
    rw [degree_iff,hn,Nat.add_sub_cancel_left] at h
    exact ⟨_,h,(hits_twist _).trans e⟩
  · rintro ⟨f,h,e⟩
    exact ⟨twist f,by rwa [degree_iff,twist_twice,hn,Nat.add_sub_cancel_left],
      (hits_twist _).trans e⟩

theorem Realizable.layer (a : Realizable K d A) (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m) :
    ∃ (S : Finset ι) (L : Layer ι) (C : ι → Output ι), S.card = m+1 ∧
      LayerCode K S L C ∧ hits (L.table K S C) = A := by
  obtain ⟨f,h,rfl⟩ := (realizable_order hn).mp a
  obtain ⟨S,L,C,c,hs,w,hc,he⟩ := (Vanishes.layer_iff lo hi).mp h
  exact ⟨S,L,C,hs,w,by ext x; simp [mem_hits,he,hc]⟩

theorem Realizable.change (a : Realizable K d A) (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m)
    (ht : (2:E) ≠ 0) (h : (3:K) = 0 ↔ (3:E) = 0) : Realizable E d A := by
  obtain ⟨S,L,C,hs,w,he⟩ := a.layer hn lo hi
  rw [realizable_order hn]
  refine ⟨_,?_,(w.hits_eq ht h).symm.trans he⟩
  simpa only [hs,Nat.add_sub_cancel] using ((w.change ht h).toWiring.lift (L := L)).order

theorem change_field (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m)
    (hk : (2:K) ≠ 0) (he : (2:E) ≠ 0) (h : (3:K) = 0 ↔ (3:E) = 0) :
    Realizable K d A ↔ Realizable E d A :=
  ⟨fun a => a.change hn lo hi he h,fun a => a.change hn lo hi hk h.symm⟩

end Mettapedia.Combinatorics.WitnessRigidity
