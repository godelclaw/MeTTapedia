import Mettapedia.Combinatorics.WitnessRigidity.Columns
import Mettapedia.Combinatorics.WitnessRigidity.Projective

/-!
# Direct reconstruction from an oriented layer

A list of output columns is a complete decoder. Keeping the input
positions directly ensures injectivity regardless of how often the
other columns are used.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}

structure Wiring (K : Type*) [Field K] (S : Finset ι) (C : ι → Output ι) : Prop where
  valid : ∀ i, (C i).column.valid K S
  direct : ∀ i ∈ S, C i = ⟨.input i,false⟩

def Layer.out (L : Layer ι) (K : Type*) [Field K] [DecidableEq K]
    (C : ι → Output ι) (z : Finset ι) :=
  univ.filter fun i => (C i).value L K z = 1

theorem Wiring.bit (w : Wiring K S C) (hz : L.score K z ≠ 0) (i : ι) :
    bit K i (L.out K C z) = (C i).value L K z := by
  rcases Output.bit (w.valid i) hz with e|e <;> simp [Layer.out,WitnessRigidity.bit,e]

theorem Wiring.project (w : Wiring K S C) (hz : z ⊆ S) :
    L.out K C z ∩ S = z := by
  ext i
  by_cases hi : i ∈ S
  · rw [mem_inter,Layer.out,mem_filter,w.direct i hi]
    simp [hi,Output.value,Column.value,WitnessRigidity.bit]
  · simp [hi,notMem_mono hz hi]

theorem Wiring.inj (w : Wiring K S C) :
    Set.InjOn (L.out K C) {z | alternatingOn S (L.score K) z ≠ 0} :=
  inverse_injOn (q := fun x => x ∩ S) (fun _ hz => w.project (alternatingOn_ne.mp hz).1)

def Layer.table (L : Layer ι) (K : Type*) [Field K] [DecidableEq K] (S : Finset ι)
    (C : ι → Output ι) :=
  transfer (L.out K C) (alternatingOn S (L.score K))

theorem Wiring.lift (w : Wiring K S C) :
    AffineLift (L.table K S C) S (L.score K) (L.out K C) := by
  refine ⟨L.linear K,fun i => ?_,fun z hz => w.project (alternatingOn_ne.mp hz).1,rfl⟩
  exact ⟨_,(C i).linear L K,fun z hz => w.bit (alternatingOn_ne.mp hz).2 i⟩

theorem Wiring.hit (w : Wiring K S C) :
    x ∈ hits (L.table K S C) ↔
      ∃ z ⊆ S, L.score K z ≠ 0 ∧ L.out K C z = x := by
  rw [mem_hits,Layer.table,transfer_ne w.inj]
  simp only [alternatingOn_ne,and_assoc]

theorem Wiring.value (w : Wiring K S C) (hs : z ⊆ S) (hz : L.score K z ≠ 0) :
    L.table K S C (L.out K C z) = (-1:K)^z.card * L.score K z := by
  rw [Layer.table,transfer_hit w.inj (alternatingOn_ne.mpr ⟨hs,hz⟩),alternatingOn,
    ite_eq_left hs]

theorem AffineLift.wiring (a : AffineLift f S g q) (b : Band S g)
    (hi : i ∈ S) (ci : slope g i ≠ 0) (he : ∀ z ⊆ S, g z = slope g i * L.score K z) :
    ∃ C, Wiring K S C ∧ ∀ z, alternatingOn S g z ≠ 0 → q z = L.out K C z := by
  have hw (j) : ∃ w : Output ι, w.column.valid K S ∧
      (j ∈ S → w = ⟨.input j,false⟩) ∧
      ∀ z, alternatingOn S g z ≠ 0 → bit K j (q z) = w.value L K z := by
    by_cases hj : j ∈ S
    · refine ⟨⟨.input j,false⟩,hj,fun _ => rfl,fun z hz => ?_⟩
      change bit K j (q z) = bit K j z
      have hh := congrArg (bit K j) (a.section_on z hz)
      simpa [bit,hj] using hh
    obtain ⟨h,hh,eq⟩ := a.reads j
    have r : BitOn S g h := by
      refine ⟨hh,fun z hz hn => ?_⟩
      rw [← eq _ (alternatingOn_ne.mpr ⟨hz,hn⟩)]
      exact bit_eq_zero_or_one K j (q z)
    obtain ⟨w,hv,ew⟩ := (b.column_iff hi ci he hh).mp r
    exact ⟨w,hv,fun h => (hj h).elim,fun z hz =>
      (eq _ hz).trans (ew _ (alternatingOn_ne.mp hz).1)⟩
  choose C hv hd eq using hw
  have w : Wiring K S C := ⟨hv,hd⟩
  refine ⟨C,w,fun z hz => ext_bit (K := K) (fun j => ?_)⟩
  obtain ⟨hs,hn⟩ := alternatingOn_ne.mp hz
  have hL : L.score K z ≠ 0 := fun h => hn (by rw [he z hs,h,mul_zero])
  rw [eq j z hz,w.bit hL]

end Mettapedia.Combinatorics.WitnessRigidity
