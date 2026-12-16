import Mettapedia.Combinatorics.WitnessRigidity.Wiring

/-!
# Complete signed normal form below three halves

The support chooses a layer complement and the output columns.
The signed mass is then fixed up to one common nonzero scalar.
No parity assumption on the copy multiplicities is needed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}

structure LayerCode (K : Type*) [Field K] (S : Finset ι) (L : Layer ι)
    (C : ι → Output ι) : Prop extends Wiring K S C where
  subset : L.active ⊆ S
  lo : 3 ≤ L.active.card
  two : (2:K) ≠ 0
  central : (3:K) ≠ 0 → L.Central

omit [Fintype ι] in
theorem Band.scaled (b : Band S g) {c : K} (hc : c ≠ 0)
    (he : ∀ z ⊆ S, g z = c * L.score K z) : Band S (L.score K) := by
  have heq : nonroots S g = nonroots S (L.score K) := by
    unfold nonroots
    congr 1
    ext z
    by_cases hz : z ⊆ S
    · simp [hz,he z hz,hc]
    · simp [hz]
  exact ⟨L.linear K,heq ▸ b.lo,heq ▸ b.hi⟩

theorem AffineLift.normalize (a : AffineLift f S g q) (b : Band S g) :
    ∃ (L : Layer ι) (C : ι → Output ι) (c : K), LayerCode K S L C ∧ c ≠ 0 ∧
      ∀ x, f x = c * L.table K S C x := by
  obtain ⟨i,hi,hc⟩ := b.direction
  obtain ⟨L,hL,he⟩ := b.layer hi hc
  obtain ⟨C,w,hw⟩ := a.wiring b hi hc he
  obtain ⟨h₂,lo,hi'⟩ := b.bounds
  rw [← hL] at lo hi'
  have hs : L.active ⊆ S := hL.symm ▸ filter_subset _ _
  have hn := b.scaled hc he
  have code : LayerCode K S L C :=
    ⟨w,hs,lo,h₂,fun h₃ => L.central hs lo (hi' h₃) h₂ h₃ hn.lo hn.hi⟩
  refine ⟨L,C,_,code,hc,fun x => ?_⟩
  rw [← a.exact,Layer.table,transfer,transfer,sum_filter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ⊆ S
  · by_cases ne : g z ≠ 0
    · rw [hw z (alternatingOn_ne.mpr ⟨hz,ne⟩)]
      simp only [alternatingOn,ite_eq_left hz,he z hz]
      split <;> ring
    · have h₀ : L.score K z = 0 := (mul_eq_zero.mp
        ((he z hz).symm.trans (not_not.mp ne))).resolve_left hc
      simp [alternatingOn,hz,not_not.mp ne,h₀]
  · simp [alternatingOn,hz]

theorem Vanishes.layer_iff (lo : 2^m < weight f) (hi : 2*weight f < 3*2^m) :
    Vanishes f m ↔ ∃ (S : Finset ι) (L : Layer ι) (C : ι → Output ι) (c : K), S.card = m+1 ∧
      LayerCode K S L C ∧ c ≠ 0 ∧ ∀ x, f x = c * L.table K S C x := by
  constructor
  · intro h
    obtain ⟨S,g,q,hs,a⟩ := (Vanishes.lift_iff lo hi).mp h
    have e : weight f = nonroots S g := a.weight_eq
    have b : Band S g := ⟨a.linear,by rw [hs,pow_succ,← e]; omega,
      by rw [hs,pow_succ,← e]; omega⟩
    obtain ⟨L,C,c,hc,hne,he⟩ := a.normalize b
    exact ⟨S,L,C,c,hs,hc,hne,he⟩
  · rintro ⟨S,L,C,c,hs,hc,_,he⟩
    rw [funext he]
    simpa only [hs,Nat.add_sub_cancel] using (hc.toWiring.lift (L := L)).order.scale c

theorem DegreeLE.layer_iff (hn : Fintype.card ι = d+m)
    (lo : 2^m < weight f) (hi : 2*weight f < 3*2^m) :
    DegreeLE f d ↔ ∃ (S : Finset ι) (L : Layer ι) (C : ι → Output ι) (c : K), S.card = m+1 ∧
      LayerCode K S L C ∧ c ≠ 0 ∧ ∀ x, twist f x = c * L.table K S C x := by
  rw [degree_iff,hn,Nat.add_sub_cancel_left]
  exact Vanishes.layer_iff (by rwa [weight_twist]) (by rwa [weight_twist])

end Mettapedia.Combinatorics.WitnessRigidity
