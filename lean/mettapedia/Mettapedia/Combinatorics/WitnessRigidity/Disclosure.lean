import Mettapedia.Combinatorics.WitnessRigidity.DisclosureChains

/-!
# Shared answers and the timing of disclosure

A row A x lists the acceptable witnesses. The decoder sees a further restriction t.
Only pairs with a feasible answer are promised. A message is one symbol from
an alphabet of size r. No limit on local computation is imposed here.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open Finset
variable {X W P : Type*} {r : ℕ}

/-- Works for witnesses and also for executable strategies with a success predicate. -/
def shared (R : X → P → Prop) (s : Set X) : Set P := {p | ∀ x ∈ s, R x p}

theorem shared_union (R : X → P → Prop) (s t : Set X) :
    shared R (s ∪ t) = shared R s ∩ shared R t := by
  ext p
  simp [shared, or_imp, forall_and]

theorem shared_iff {Y : Type*} (R : X → P → Prop) (o : X → Y) :
    (∃ g : Y → P, ∀ x, R x (g (o x))) ↔
      ∀ y, (shared R {x | o x = y}).Nonempty := by
  constructor
  · rintro ⟨g,h⟩ y
    exact ⟨g y,fun x e => (show o x = y from e) ▸ h x⟩
  · intro h
    choose g hg using h
    exact ⟨g,fun x => hg _ x rfl⟩

def feasible (A : X → Finset W) (t : Finset W) (x : X) :=
  ∃ w ∈ t, w ∈ A x

def covers (A : X → Finset W) (t d : Finset W) :=
  ∀ x, feasible A t x → feasible A d x

/-- After seeing t, the encoder can use any index in the decoder's menu. -/
def Early (A : X → Finset W) (allowed : Finset W → Prop) (r : ℕ) :=
  ∀ t, allowed t → ∃ d : Finset W, d ⊆ t ∧ d.card ≤ r ∧ covers A t d

/-- A fixed summary is sent before t is disclosed. -/
def Late (A : X → Finset W) (allowed : Finset W → Prop) (r : ℕ) :=
  ∃ e : X → Fin r, ∀ t, allowed t → ∃ d : Fin r → W,
    ∀ x, feasible A t x → d (e x) ∈ t ∧ d (e x) ∈ A x

/-- Every retained column has a row that accepts only that column among them. -/
def Matching (A : X → Finset W) (s : Finset W) :=
  ∀ w ∈ s, ∃ x, w ∈ A x ∧ ∀ v ∈ s, v ∈ A x → v = w

variable {A : X → Finset W} {allowed : Finset W → Prop} {s t : Finset W}

theorem early_decoder [Nonempty W] : Early A allowed r ↔
    ∀ t, allowed t → ∃ d : Fin r → W, ∀ x, feasible A t x →
      ∃ i, d i ∈ t ∧ d i ∈ A x := by
  classical
  constructor
  · intro h t ht
    obtain ⟨s,sub,b,ok⟩ := h t ht
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥s ≤ Fintype.card (Fin r) by simpa using b)
    let g : ↥s → W := Subtype.val
    let d := Function.extend f g (fun _ => Classical.arbitrary W)
    refine ⟨d,fun x hx => ?_⟩
    obtain ⟨w,hw,ha⟩ := ok x hx
    refine ⟨f ⟨w,hw⟩,?_⟩
    simp only [d,f.injective.extend_apply,g]
    exact ⟨sub hw,ha⟩
  · intro h t ht
    obtain ⟨d,hd⟩ := h t ht
    refine ⟨(univ.image d) ∩ t,inter_subset_right,
      (card_le_card inter_subset_left).trans (card_image_le.trans (by simp)),fun x hx => ?_⟩
    obtain ⟨i,hi,ha⟩ := hd x hx
    exact ⟨d i,mem_inter.mpr ⟨mem_image_of_mem d (mem_univ _),hi⟩,ha⟩

theorem private_menu (A : X → Finset W) (t : Finset W) :
    ∃ d ⊆ t, covers A t d ∧ Matching A d := by
  classical
  let menus := t.powerset.filter (covers A t)
  obtain ⟨d,hd,minimal⟩ := exists_minimal (s := menus)
    ⟨t,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ h => h⟩⟩
  obtain ⟨sub,ok⟩ := mem_filter.mp hd
  refine ⟨d,mem_powerset.mp sub,ok,fun w hw => ?_⟩
  have fail : ¬ covers A t (d.erase w) := by
    intro he
    have le := minimal (y := d.erase w) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),he⟩)
      (erase_subset _ _)
    exact notMem_erase w d (le hw)
  unfold covers at fail
  push Not at fail
  obtain ⟨x,hx,bad⟩ := fail
  have unique : ∀ v ∈ d, v ∈ A x → v = w := by
    intro v hv ha
    by_contra ne
    exact bad ⟨v,mem_erase.mpr ⟨ne,hv⟩,ha⟩
  obtain ⟨v,hv,ha⟩ := ok x hx
  exact ⟨x,unique v hv ha ▸ ha,unique⟩

theorem Matching.forced (m : Matching A s) {d : Finset W} (sub : d ⊆ s)
    (ok : covers A s d) : s ⊆ d := by
  intro w hw
  obtain ⟨x,hx,u⟩ := m w hw
  obtain ⟨v,hv,ha⟩ := ok x ⟨w,hw,hx⟩
  exact u v (sub hv) ha ▸ hv

/-- Exact early cost for every downward closed family of restrictions. -/
theorem early_iff (down : ∀ t, allowed t → ∀ s ⊆ t, allowed s) :
    Early A allowed r ↔ ∀ s, allowed s → Matching A s → s.card ≤ r := by
  constructor
  · intro h s hs m
    obtain ⟨d,sub,b,ok⟩ := h s hs
    exact (card_le_card (m.forced sub ok)).trans b
  · intro h t ht
    obtain ⟨d,sub,ok,m⟩ := private_menu A t
    exact ⟨d,sub,h d (down t ht d sub) m,ok⟩

/-- All input groups can have a common answer up to any prescribed proper size. -/
theorem omission (s : Set W) :
    (shared (fun x w : W => w ≠ x) s).Nonempty ↔ s ≠ Set.univ := by
  constructor
  · rintro ⟨w,hw⟩ rfl
    exact hw w (Set.mem_univ _) rfl
  · intro h
    obtain ⟨w,hw⟩ := Set.nonempty_compl.mpr h
    exact ⟨w,fun x hx e => hw (e.symm ▸ hx)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
