import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountSign

/-!
# Conversion to ordinary counting circuits with logarithmic additive cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable [Fintype W] {S : Pool X} {C : Bank W} {V : X × W → Bool} {T : Pool Y}

theorem value_default (C : Bank W) : value C.read C.default = 0 := by
  suffices hh : ∀ l : List (W → Bool), (∀ f ∈ l, f C.default = false) →
      value l C.default = 0 from hh _ C.read_default
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons f l ih =>
    intro h
    simp [value,h f List.mem_cons_self,ih (fun g hg => h _ (List.mem_cons_of_mem _ hg))]

theorem cut_cost {v : Y → W} (h : n < 2^C.width) (hv : Access T v C.read) :
    Size T (fun y => decide (value C.read (v y) < n)) (6*C.width) := by
  obtain ⟨w,hw⟩ := C.num_bij.surjective ⟨n,h⟩
  have he : value C.read w = n := congrArg Fin.val hw
  have hv' : Access (start T) v C.read := fun f hf => mem_union_left _ (hv f hf)
  have hw' : Access (start T) (fun _ => w) C.read := by
    intro f _
    exact mem_union_right _ (constant_iff.mp (by rintro ⟨_,_,hn⟩; exact hn rfl))
  have hh := comparator hv' hw'
  rw [← he]
  exact hh.map (e := id) (fun _ hf => hf)

theorem sign_cost {v : Y → W} {B : Y → Bool} (hp : 1 < p) (h : p-1 < 2^C.width)
    (hv : Access T v C.read) (hb : Size T B b) :
    Size T (fun y => checkSign C p (B y) (v y)) (b+8*C.width+2) := by
  have he : (fun y => checkSign C p (B y) (v y)) = fun y =>
      decide (v y = C.default) || (B y && decide (value C.read (v y) < p-1)) := by
    funext y
    cases h₁ : B y
    · simp [checkSign]
    by_cases h₂ : v y = C.default
    · have h₃ : 0 < p-1 := by omega
      simp [checkSign,h₂,value_default,h₃]
    simp [checkSign,h₂]
  rw [he]
  exact ((blank C hv).disj (hb.conj (cut_cost h hv))).more (by omega)

variable [Fintype Y]

theorem add_sign (D : Bank Y) {A B : X × Y → Bool}
    (hp : 1 < p) (h : p-1 < 2^C.width)
    (ha : Size (ports S D) A a) (hb : Size (ports S D) B b) :
    Size (ports S (D.prod C)) (unsigned C p A B) (a+b+8*C.width+3) := by
  have hv : Access (ports S (D.prod C)) (fun z => z.2.2) C.read := by
    intro f hf
    exact ports_right S (g := f ∘ Prod.snd) (C := D.prod C)
      (List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
  exact ((ha.map (left_input S D C)).conj
    (sign_cost hp h hv (hb.map (left_input S D C)))).more (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
