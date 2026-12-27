import Mettapedia.Combinatorics.WitnessRigidity.LexChainsCode
import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesGroups

/-!
# Selection from any partially ordered alphabet

A report carries all information available to the decoder. On any
chain of inputs its values can be covered by g chains. Conversely it
suffices to realize reports with g ordered monotone phases.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

variable {C : W → X → Prop} {s : Finset W} {H : Set X}
  {allowed : Set X → Prop}

/-- Only the report is passed to the unrestricted decoder. -/
def Solves (C : W → X → Prop) (s : Finset W) (allowed : Set X → Prop)
    (adm : (Set X → Y) → Prop) :=
  ∃ (q : Set X → Y) (decode : Y → Option W), adm q ∧
    ∀ U, allowed U → Good C s U (decode (q U))

variable [PartialOrder Y] {adm : (Set X → Y) → Prop}

/-- The requirement for the lower bound is local to each chain. -/
def Limits (adm : (Set X → Y) → Prop) (g : ℕ) :=
  ∀ q, adm q → ∀ T, Comparable (· ⊆ ·) T → Packing (T.image q) g

def Allows (adm : (Set X → Y) → Prop) (g : ℕ) :=
  ∀ q, Phases (· ⊆ ·) q g → adm q

theorem need (limits : Limits adm g) (detect : Detects C s H)
    (available : ∀ d ⊆ s, allowed (probe C s H d)) (h : Solves C s allowed adm) :
    ∃ (D : Finset Y), Packing D g ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < D.card := by
  obtain ⟨q,decode,hq,ok⟩ := h
  obtain ⟨t,sub,rep,best⟩ := minimum C s
  obtain ⟨T,_,chain,count⟩ := forced_chain detect best (decode ∘ q)
    (fun d hd => ok _ (available d hd)) s (Subset.refl _) (k := t.card) (by simp)
  refine ⟨T.image q, limits q hq T chain, t, sub, rep, count.trans_le ?_⟩
  rw [← image_image]
  exact card_image_le

theorem priority {t : Finset W} (sub : t ⊆ s) (rep : Represents C s t) (size : t.card < n) :
    ∃ (p : Set X → Fin n) (ans : Fin n → Option W),
      Monotone p ∧ ∀ U, Good C s U (ans (p U)) := by
  obtain ⟨q, next, mq, small, ok⟩ := groups (n := n) (d := t) (k := 1) Nat.one_pos none
    (by simpa using size)
  have mono : Monotone (eligible C t) := by
    intro U V le w hw
    obtain ⟨inT, x, hx, e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨inT, x, le hx, e⟩
  refine ⟨q ∘ eligible C t, fun i => (next i).2, mq.comp mono, fun U => transfer sub rep ?_⟩
  have empty (i) : (next i).1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (small i).2))
  have sol := ok (eligible C t U) _ (.inr ⟨by simp [empty,Hit], rfl⟩)
  simp only [Function.comp_apply]
  rcases sol with ⟨w, hw, h, out⟩ | ⟨miss, out⟩
  · rw [out]; exact ⟨hw, h⟩
  · rw [out]; exact miss

theorem suffice (allows : Allows adm g) {D : Finset Y} (pack : Packing D g)
    {t : Finset W} (sub : t ⊆ s) (rep : Represents C s t) (size : t.card < D.card) :
    Solves C s allowed adm := by
  obtain ⟨p,ans,mono,ok⟩ := priority sub rep size
  obtain ⟨c, inj, ⟨phase,hp,inc⟩, _⟩ := pack.code
  let _ : Nonempty (Fin D.card) := ⟨⟨0, (Nat.zero_le _).trans_lt size⟩⟩
  have inv := Function.leftInverse_invFun inj
  refine ⟨c ∘ p, ans ∘ Function.invFun c, allows _ ⟨phase ∘ p, fun U => hp _,
    fun _ _ le => inc (mono le)⟩, fun U _ => ?_⟩
  simp only [Function.comp_apply, inv _]
  exact ok U

theorem criterion (limits : Limits adm g) (allows : Allows adm g)
    (detect : Detects C s H) (available : ∀ d ⊆ s, allowed (probe C s H d)) :
    Solves C s allowed adm ↔
      ∃ (D : Finset Y), Packing D g ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < D.card := by
  refine ⟨need limits detect available, ?_⟩
  rintro ⟨D,pack,t,sub,rep,size⟩
  exact suffice allows pack sub rep size

theorem ranked [Fintype Y] [LinearOrder Z] [Fintype Z] {r : Y → Z} (sys : System r)
    (limits : Limits adm g) (allows : Allows adm g)
    (detect : Detects C s H) (available : ∀ d ⊆ s, allowed (probe C s H d)) :
    Solves C s allowed adm ↔
      ∃ t ⊆ s, Represents C s t ∧ t.card < volume r g 1 := by
  rw [criterion limits allows detect available]
  constructor
  · rintro ⟨D,pack,t,sub,rep,size⟩
    exact ⟨t,sub,rep,size.trans_le (pack.bound sys.strict)⟩
  obtain ⟨D,pack,eq⟩ := sys.maximum g
  exact fun h => ⟨D,pack,eq.symm ▸ h⟩

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
