import Mettapedia.Combinatorics.WitnessRigidity.ServiceSwitch

/-!
# An improving path only needs its threshold level and one exit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {A B : Z → Z → Prop} {E F : Finset Z} {k : ℚ} {w : Z → ℚ}
variable {a b : Z}

/-- At every destination in E, the second relation is also available. -/
def pathOn (A B : Z → Z → Prop) (E : Finset Z) :=
  Relation.ReflTransGen (fun u v => A u v ∨ v ∈ E ∧ B u v)

theorem enlarge_path (hs : E ⊆ F) (hp : pathOn A B E a b) : pathOn A B F a b := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih => exact Relation.ReflTransGen.tail ih (ht.imp_right fun h => ⟨hs h.1,h.2⟩)

theorem enters (hm : ∀ u v, A u v → w u ≤ w v)
    (hp : pathOn A B E a b) (ha : k < w a) (hb : w b ≤ k) :
    ∃ u v, k < w u ∧ w v ≤ k ∧ v ∈ E ∧ B u v := by
  induction hp with
  | refl => exact (ha.not_ge hb).elim
  | @tail z t _ ht ih =>
    rcases le_or_gt (w z) k with hz|hz
    · exact ih hz
    exact ⟨z,t,hz,hb,ht.resolve_left fun h => hz.not_ge ((hm _ _ h).trans hb)⟩

theorem exits (hm : ∀ u v, A u v → w u ≤ w v)
    (hp : pathOn A B E a b) (ha : k ≤ w a) (hb : w b < k) :
    ∃ u v, k ≤ w u ∧ w v < k ∧ v ∈ E ∧ B u v := by
  induction hp with
  | refl => exact (hb.not_ge ha).elim
  | @tail z t _ ht ih =>
    rcases lt_or_ge (w z) k with hz|hz
    · exact ih hz
    exact ⟨z,t,hz,hb,ht.resolve_left fun h => hb.not_ge (hz.trans (hm _ _ h))⟩

def through (A B : Z → Z → Prop) (E : Finset Z) (w : Z → ℚ) (k : ℚ) (t : Z) :=
  ∃ u v, k < w u ∧ w v = k ∧ v ∈ E ∧ B u v ∧
    pathOn A B (E.filter fun z => w z = k) v t

def bridge (A B : Z → Z → Prop) (E : Finset Z) (w : Z → ℚ) (k : ℚ) :=
  ∃ t v, through A B E w k t ∧ w t = k ∧ w v < k ∧ v ∈ E ∧ B t v

theorem trim (hm : ∀ u v, A u v → w u ≤ w v)
    (hp : pathOn A B E a b) (ha : k < w a) (hb : w b < k) :
    (∃ u v, k < w u ∧ w v < k ∧ v ∈ E ∧ B u v) ∨ bridge A B E w k := by
  by_contra! hn
  suffices hh : k < w b ∨ w b = k ∧ through A B E w k b by
    exact hh.elim (fun h => h.not_ge hb.le) fun h => hb.ne h.1
  clear hb
  induction hp with
  | refl => exact Or.inl ha
  | @tail z t _ ht ih =>
    rcases lt_trichotomy k (w t) with hh|hh|hh
    · exact Or.inl hh
    · refine Or.inr ⟨hh.symm,?_⟩
      rcases ih with h|⟨_,u,v,hu,hv,he,hb,hp⟩
      · obtain ⟨he,hb⟩ := ht.resolve_left (fun hl => h.not_ge ((hm _ _ hl).trans_eq hh.symm))
        exact ⟨z,t,h,hh.symm,he,hb,Relation.ReflTransGen.refl⟩
      exact ⟨u,v,hu,hv,he,hb,Relation.ReflTransGen.tail hp
        (ht.imp_right fun h => ⟨mem_filter.mpr ⟨h.1,hh.symm⟩,h.2⟩)⟩
    exfalso
    rcases ih with h|⟨h,hc⟩
    · obtain ⟨he,hb⟩ := ht.resolve_left (fun hl => hh.not_ge (h.le.trans (hm _ _ hl)))
      exact hn.1 z t h hh he hb
    obtain ⟨he,hb⟩ := ht.resolve_left (fun hl => hh.not_ge (h.ge.trans (hm _ _ hl)))
    exact hn.2 ⟨z,t,hc,h,hh,he,hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
