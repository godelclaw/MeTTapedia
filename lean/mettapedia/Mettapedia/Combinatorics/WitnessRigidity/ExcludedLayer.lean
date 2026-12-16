import Mettapedia.Combinatorics.WitnessRigidity.ChangeField
import Mettapedia.Combinatorics.WitnessRigidity.SliceIdeals

/-!
# Which fields realize an excluded Hamming layer?

A missing interior layer can occur alone precisely when no other
level has its residue. Copying, pinning and inverting coordinates
preserves the obstruction and never changes the criterion.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}
variable {E : Type*} [Field E] [DecidableEq E] {A : Finset (Finset ι)}

structure Excludes (A : Finset (Finset ι)) (S : Finset ι) (L : Layer ι)
    (q : Finset ι → Finset ι) : Prop where
  subset : L.active ⊆ S
  interior : 0 < L.level ∧ L.level < L.active.card
  direct : ∀ z ⊆ S, q z ∩ S = z
  exact : ∀ x, x ∈ A ↔ ∃ z ⊆ S, L.count z ≠ L.level ∧ q z = x

omit [Fintype ι] in
theorem Excludes.project (a : Excludes A S L q) (hz : z ⊆ S) :
    (∃ x ∈ A, x ∩ S = z) ↔ L.count z ≠ L.level := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy,hn,rfl⟩ := (a.exact _).mp hx
    rwa [← he,a.direct y hy]
  · exact fun hn => ⟨_,(a.exact _).mpr ⟨z,hz,hn,rfl⟩,a.direct z hz⟩

omit [Fintype ι] in
theorem Excludes.injective (a : Excludes A S L q) :
    Set.InjOn (fun x => x ∩ S) (A : Set (Finset ι)) := by
  intro x hx y hy he
  obtain ⟨u,hu,_,rfl⟩ := (a.exact x).mp hx
  obtain ⟨v,hv,_,rfl⟩ := (a.exact y).mp hy
  change q u ∩ S = q v ∩ S at he
  rw [a.direct _ hu,a.direct _ hv] at he
  rw [he]

theorem Excludes.unique (a : Excludes A S L q) (hn : Fintype.card ι = d+m)
    (hs : S.card = m+1) (r : Realizable K d A) : L.Unique K := by
  obtain ⟨f,h,rfl⟩ := (realizable_order hn).mp r
  obtain ⟨g,hg,he⟩ := h.affine_face hs.le
  apply (L.affine_iff a.subset a.interior.1 a.interior.2 K).mp
  refine ⟨g,hg,fun z hz => ?_⟩
  have inj : Set.InjOn (fun x => x ∩ S) {x | f x ≠ 0} :=
    fun x hx y hy => a.injective (mem_hits.mpr hx) (mem_hits.mpr hy)
  have eq : face f S z ≠ 0 ↔ L.count z ≠ L.level := by
    rw [← a.project hz]
    change transfer (fun x => x ∩ S) f z ≠ 0 ↔ _
    simp only [transfer_ne inj,mem_hits]
  rw [he,alternatingOn_ne,and_iff_right hz] at eq
  exact not_iff_not.mp eq

theorem Excludes.realizable_iff (a : Excludes A S L (L.out K C)) (w : Wiring K S C)
    (hc : (3:K) ≠ 0) (hn : Fintype.card ι = d+m) (hs : S.card = m+1) :
    Realizable E d A ↔ L.Unique E := by
  refine ⟨a.unique hn hs,fun u => ?_⟩
  have ht : (3:K) = 0 → (3:E) = 0 := fun h => (hc h).elim
  have w' := w.change ht
  rw [realizable_order hn]
  refine ⟨L.table E S C,?_,?_⟩
  · simpa only [hs,Nat.add_sub_cancel] using (w'.lift (L := L)).order
  · ext x
    rw [w'.hit,a.exact]
    simp only [ne_eq,u.zero,w.out_change ht]

theorem LayerCode.excludes (w : LayerCode K S L C) (hc : (3:K) ≠ 0) :
    Excludes (hits (L.table K S C)) S L (L.out K C) := by
  have h := w.central hc
  refine ⟨w.subset,?_,fun _ hz => w.toWiring.project hz,fun x => ?_⟩
  · unfold Layer.Central at h
    omega
  · rw [w.toWiring.hit]
    simp only [ne_eq,h.zero_iff w.two hc]

theorem Realizable.excluded (a : Realizable K d A) (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m) (hc : (3:K) ≠ 0) :
    ∃ (S : Finset ι) (L : Layer ι) (C : ι → Output ι), S.card = m+1 ∧
      Wiring K S C ∧ L.Central ∧ Excludes A S L (L.out K C) := by
  obtain ⟨S,L,C,hs,w,rfl⟩ := a.layer hn lo hi
  exact ⟨S,L,C,hs,w.toWiring,w.central hc,w.excludes hc⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq K] in
theorem Layer.Central.ternary (c : L.Central) (hp : (3:K) = 0) :
    L.Unique K ↔ L.active.card ≤ 4 := by
  rw [L.unique_iff]
  unfold Layer.Central at c
  constructor
  · intro h
    have := h 3 (by decide) (by rwa [Nat.cast_three])
    omega
  · intro h p hl he
    have : 3 ≤ p := by
      by_contra! h
      rcases (show p=1 ∨ p=2 by omega) with rfl|rfl
      · simp at he
      · rw [Nat.cast_two] at he
        exact one_ne_zero (show (1:K) = 0 by linear_combination hp - he)
    omega

theorem LayerCode.second_iff (w : LayerCode K S L C) (hc : (3:K) ≠ 0)
    (hs : S.card = m+1) (lo : 2^m < weight (L.table K S C))
    (hi : 2 * weight (L.table K S C) < 3*2^m) :
    4 * weight (L.table K S C) = 5 * 2^m ↔ L.active.card ≤ 4 := by
  obtain ⟨k,hk⟩ : ∃ k, L.active.card = k+1 := ⟨L.active.card-1,by have := w.lo; omega⟩
  have hr := L.root_count w.subset K
  have he : weight (L.table K S C) = nonroots S (L.score K) := w.toWiring.lift.weight_eq
  rw [← he,hs,hk,Nat.add_sub_add_right,pow_succ,mul_comm (2^m)] at hr
  let a := 1 - (L.level:K)
  change 2^(m-k) * walk a k + weight (L.table K S C) = 2*2^m at hr
  have hm : k ≤ m := by have := card_le_card w.subset; omega
  have hp : (2:ℕ)^(m-k)*2^k = 2^m := by rw [← pow_add,Nat.sub_add_cancel hm]
  obtain ⟨ha,hb⟩ := walk_limits a hm lo hi hr
  have pos := Nat.two_pow_pos m
  rcases walk_class a hc ha hb with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
  all_goals rw [e] at hr; norm_num at hp; omega

/-- Starting with a support realizable in a field of characteristic
zero or at least five, its simultaneous realizability in characteristic
three is decided by just the weight. The reverse starting hypothesis
would fail because an extra residue column is allowed in characteristic
three. -/
theorem Realizable.ternary_iff (a : Realizable K d A) (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m) (hc : (3:K) ≠ 0)
    (hp : (3:E) = 0) : Realizable E d A ↔ 4*A.card = 5*2^m := by
  obtain ⟨S,L,C,hs,w,rfl⟩ := a.layer hn lo hi
  rw [(w.excludes hc).realizable_iff w.toWiring hc hn hs,(w.central hc).ternary hp]
  exact (w.second_iff hc hs lo hi).symm

end Mettapedia.Combinatorics.WitnessRigidity
