import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor
import Mettapedia.Combinatorics.WitnessRigidity.ProbeTransfer

/-!
# Sparse incidence tables for the independent-set predicate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead ProbeProjection LabelCover SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I L : Type*}

/-- A label names a nonempty conjunction. Each row lists the conjunctions
that require one particular bit to be true. -/
def Enabled (T : I → Finset L) (x : Bits I) (a : L) :=
  (∃ i, a ∈ T i) ∧ ∀ i, a ∈ T i → x i = true

def Represents (T : I → Finset L) (P : Bits I → Prop) :=
  ∀ x, P x ↔ ¬ ∃ a, Enabled T x a

variable {G : I → I → Prop} {side : I → Bool}

def orderPair (side : I → Bool) (i j : I) := if side i then (i,j) else (j,i)

theorem swap (hc : Across G side) {i j : I} (h : G i j) :
    orderPair side i j = orderPair side j i := by
  have hn := hc i j h
  cases hi : side i <;> cases hj : side j <;> simp_all [orderPair]

theorem endpoint {i j u v : I} (h : orderPair side i j = orderPair side u v) :
    i = u ∨ i = v := by
  unfold orderPair at h
  split_ifs at h <;> simp_all

variable [Fintype I]

theorem table (hs : ∀ i j, G i j → G j i) (hc : Across G side)
    (e : I × I → L) (he : ∀ i j u v, G i j → G u v →
      e (orderPair side i j) = e (orderPair side u v) →
      orderPair side i j = orderPair side u v) :
    ∃ T : I → Finset L, (∀ i, (T i).card ≤ (nb G i).card) ∧ Represents T (Legal G) := by
  let T (i : I) := (nb G i).image fun j => e (orderPair side i j)
  have ht (i : I) (a : L) : a ∈ T i ↔ ∃ j, G i j ∧ e (orderPair side i j) = a := by
    simp [T]
  refine ⟨T,fun _ => card_image_le,?_⟩
  intro x
  constructor
  · rintro hx ⟨a,⟨⟨i,hi⟩,ha⟩⟩
    obtain ⟨j,hg,heq⟩ := (ht i a).mp hi
    apply hx hg (ha i hi)
    exact ha j ((ht j a).mpr ⟨i,hs i j hg,by rw [← swap hc hg,heq]⟩)
  · intro hn i j hg hi hj
    apply hn
    refine ⟨e (orderPair side i j),⟨i,(ht i _).mpr ⟨j,hg,rfl⟩⟩,?_⟩
    intro u hu
    obtain ⟨v,hv,heq⟩ := (ht u _).mp hu
    rcases endpoint (he u v i j hv hg heq) with rfl|rfl <;> assumption

theorem graph_table [Fintype L] (hs : ∀ i j, G i j → G j i) (hc : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (hq : 2 ≤ Fintype.card L)
    (hroom : 100 * Fintype.card I ≤ Fintype.card L) :
    ∃ T : I → Finset L, (∀ i, (T i).card ≤ 100) ∧ Represents T (Legal G) := by
  have hn : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(arcs G) ≤ Fintype.card L by
      rw [Fintype.card_coe]
      exact (arc_limit hd).trans hroom)
  let e (p : I × I) := if h : p ∈ arcs G then u ⟨p,h⟩ else Classical.choice hn
  have hm (i j : I) (h : G i j) : orderPair side i j ∈ arcs G := by
    cases he : side i <;> simp [orderPair,he,h,hs i j h]
  have he (i j v w : I) (h : G i j) (h' : G v w)
      (heq : e (orderPair side i j) = e (orderPair side v w)) :
      orderPair side i j = orderPair side v w := by
    simp only [e,dite_eq_left (hm i j h),dite_eq_left (hm v w h')] at heq
    exact congrArg Subtype.val (u.injective heq)
  obtain ⟨T,ht,h⟩ := table hs hc e he
  exact ⟨T,fun i => (ht i).trans (hd i),h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
