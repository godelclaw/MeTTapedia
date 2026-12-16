import Mettapedia.Combinatorics.WitnessRigidity.LayerExchange

/-!
# The exchange derivative and its inverse construction

An exchange derivative lowers degree, layer weights and the
dimension by one, one and two respectively. Multiplying by the
difference of the two removed bits lifts a separator back.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}
  {a b : ι} {x y : Finset ι}

def delta (a b : ι) (f : Finset ι → K) (x : Finset (rest a b)) :=
  f (insert a (embed _ x)) - f (insert b (embed _ x))

theorem delta_law (K : Type*) [Field K] (a b : ι) (d : ℕ) :
    LinearLaw (fun f : Finset ι → K => Cost (delta a b f) d) := by
  constructor
  · have e : delta a b (fun _ => (0:K)) = fun _ => 0 := by funext x; simp [delta]
    rw [e]
    exact (Cost.constant _).mono (Nat.zero_le _)
  · intro f g h k
    have e : delta a b (fun x => f x + g x) = fun x => delta a b f x + delta a b g x := by
      funext x; unfold delta; ring
    rw [e]
    exact h.add k
  intro c f h
  have e : delta a b (fun x => c * f x) = fun x => c * delta a b f x := by
    funext x; unfold delta; ring
  rw [e]
  exact ((Cost.constant _).mul h).mono (by omega)

omit [Fintype ι] in
theorem insert_monomial (K : Type*) [Field K] (a : ι) (t x : Finset ι) :
    monomial K t (insert a x) = monomial K (t.erase a) x := by
  have eq : t ⊆ insert a x ↔ t.erase a ⊆ x := by
    simp [subset_iff]
    grind
  simp only [monomial,eq]

theorem cut_monomial (K : Type*) [Field K] {s t : Finset ι} (ht : t.card ≤ d)
    (ne : a ≠ b) (ha : a ∈ t ∨ b ∈ t) (miss : b ∉ s) :
    Cost (fun x => monomial K t (insert a (embed s x))) (d-1) := by
  by_cases hm : a ∈ t
  · simp_rw [insert_monomial]
    exact (embed_degree (monomial_cost K (t.erase a)).degree s).cost.mono
      (by rw [card_erase_of_mem hm]; omega)
  have he (x : Finset s) : ¬t ⊆ insert a (embed s x) := by
    intro inc
    have e := (mem_insert.mp (inc (ha.resolve_left hm))).resolve_left ne.symm
    exact miss (embed_subset s x e)
  simp_rw [monomial,ite_eq_right (he _)]
  exact (Cost.constant _).mono (Nat.zero_le _)

theorem delta_degree (hf : DegreeLE f d) (ne : a ≠ b) :
    DegreeLE (delta a b f) (d-1) := by
  apply Cost.degree
  apply hf.test id (delta_law K a b (d-1))
  intro t ht
  change Cost (delta a b (monomial K t)) (d-1)
  by_cases h : a ∈ t ∨ b ∈ t
  · exact (cut_monomial K ht ne h (by simp [rest])).sub
      (cut_monomial K ht ne.symm h.symm (by simp [rest]))
  push Not at h
  have e : delta a b (monomial K t) = fun _ => 0 := by
    funext x
    simp only [delta,insert_monomial,erase_eq_of_notMem h.1,erase_eq_of_notMem h.2,sub_self]
  rw [e]
  exact (Cost.constant _).mono (Nat.zero_le _)

def shift (E : Set ℕ) (s : ℕ) : Set ℕ := {i | i+s ∈ E}

@[simp] theorem shift_zero (E : Set ℕ) : shift E 0 = E := by ext; simp [shift]

@[simp] theorem shift_once (E : Set ℕ) (s : ℕ) : shift (shift E 1) s = shift E (s+1) := by
  ext
  simp [shift,add_assoc]

theorem descend (hf : DegreeLE f d) (z : ∀ x, x.card ∈ E → f x = 0)
    (hx : x.card = j) (hy : y.card = j) (ne : f x ≠ f y) :
    0 < d ∧ 0 < j ∧ j < Fintype.card ι ∧
      ∃ a b : ι, a ≠ b ∧ Separates K (rest a b) (d-1) (shift E 1) (j-1) := by
  have pos : 0 < d := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact ne (degree_zero_constant hf _ _)
  obtain ⟨a,b,t,ab,ha,hb,ht,diff⟩ := exchange hx hy ne
  have hi := card_le_univ (insert a (insert b t))
  rw [card_insert_of_notMem (by simp [ab,ha]),card_insert_of_notMem hb] at hi
  refine ⟨pos,by omega,by omega,a,b,ab,_,delta_degree hf ab,?_,
    restrictTo (rest a b) t,?_,?_⟩
  · intro s hs
    obtain ⟨h,k⟩ := rest_avoids a b s
    rw [delta,z _ (by rw [card_insert_of_notMem h,embed_card]; exact hs),
      z _ (by rw [card_insert_of_notMem k,embed_card]; exact hs),sub_self]
  · rw [← embed_card,embed_restrict,inter_eq_left.mpr (subset_rest.mpr ⟨ha,hb⟩)]
    omega
  · rw [delta,embed_restrict,inter_eq_left.mpr (subset_rest.mpr ⟨ha,hb⟩)]
    exact sub_ne_zero.mpr diff

theorem rest_size {a b : ι} (ha : a ∈ x) (hb : b ∉ x) :
    (restrictTo (rest a b) x).card + 1 = x.card := by
  have e : x ∩ rest a b = x.erase a := by
    ext i
    simp [rest]
    grind
  rw [← embed_card,embed_restrict,e,card_erase_add_one ha]

theorem back (a b : ι) (x : Finset (rest a b)) :
    restrictTo (rest a b) (insert a (embed _ x)) = x := by
  ext i
  have ne : (i : ι) ≠ a := by have := i.property; simp [rest] at this; exact this.1
  simp [restrictTo,ne,embed]

theorem rest_size' {a b : ι} (ha : a ∉ x) (hb : b ∈ x) :
    (restrictTo (rest a b) x).card + 1 = x.card := by
  rw [show rest a b = rest b a by simp [rest,pair_comm a b]]
  exact rest_size hb ha

theorem ascend (ne : a ≠ b) (h : Separates K (rest a b) d (shift E 1) j) :
    Separates K ι (d+1) E (j+1) := by
  obtain ⟨g,hg,z,x,hx,nz⟩ := h
  let f (s : Finset ι) := g (restrictTo (rest a b) s) * (bit K a s - bit K b s)
  have hc := (LinearForm.bit K a).cost.sub (LinearForm.bit K b).cost
  refine ⟨f,((restrict_degree _ hg).cost.mul hc).degree,?_,
    insert a (embed _ x),?_,?_⟩
  · intro s hs
    have kill (e : (restrictTo (rest a b) s).card + 1 = s.card) : f s = 0 := by
      have mem : (restrictTo (rest a b) s).card ∈ shift E 1 := by
        change (restrictTo (rest a b) s).card + 1 ∈ E
        rwa [e]
      simp [f,z _ mem]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · simp [f,bit,ha,hb]
    · exact kill (rest_size ha hb)
    · exact kill (rest_size' ha hb)
    · simp [f,bit,ha,hb]
  · rw [card_insert_of_notMem (rest_avoids _ _ _).1,embed_card,hx]
  · simp [f,back,bit,ne.symm,(rest_avoids a b x).2,nz]

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
