import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryLive

/-!
# The ternary bound across the interfaces in use
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {A : Type*} {a : A} {r : Bits I → ℕ → A}

variable [Fintype I]

def live (M : Machine I Q) (r : Bits I → ℕ → A) (a : A) :=
  univ.filter (Crosses M r a)

theorem mem_live : i ∈ live M r a ↔ Crosses M r a i := by simp [live]

abbrev Record (M : Machine I Q) (r : Bits I → ℕ → A) :=
  Option (Σ a : A, (live M r a → Option Bool))

def Records (M : Machine I Q) (r : Bits I → ℕ → A) (f : Test I) :
    Record M r → Prop
  | none => f = (fun _ => False)
  | some ⟨a,p⟩ =>
    ∃ x t, Wins M x ∧ f = after M x t ∧ r x t = a ∧
      ∀ i : live M r a, trit M x t i = p i

theorem records (r : Bits I → ℕ → A) (hf : f ∈ bank M) :
    ∃ c, Records M r f c := by
  rcases realized hf with h|⟨x,t,hx,rfl⟩
  · exact ⟨none,h⟩
  exact ⟨some ⟨r x t,fun i => trit M x t i⟩,x,t,hx,rfl,rfl,fun _ => rfl⟩

theorem Online.unique (hr : Online M r) (c : Record M r)
    (hf : Records M r f c) (hg : Records M r g c) : f = g := by
  match c with
  | none => exact Eq.trans hf (Eq.symm hg)
  | some ⟨a,p⟩ =>
    obtain ⟨x,t,hx,rfl,ht,he⟩ := hf
    obtain ⟨y,u,hy,rfl,hu,he'⟩ := hg
    apply hr.merge hx hy ht hu
    intro i hi
    let j : live M r a := ⟨i,mem_live.mpr hi⟩
    exact (he j).trans (he' j).symm

variable [Fintype A]

theorem Online.count (hr : Online M r) :
    Fintype.card (bank M) ≤ (∑ a, 3 ^ (live M r a).card) + 1 := by
  have hc : ∀ f : bank M, ∃ c, Records M r f.val c := fun f => records r f.property
  choose e he using hc
  have hi : Function.Injective e := by
    intro f g h
    exact Subtype.ext (hr.unique (e g) (h ▸ he f) (he g))
  apply (Fintype.card_le_of_injective e hi).trans_eq
  simp [Record,Fintype.card_sigma]

theorem Online.bounded (hr : Online M r) (hb : ∀ a, (live M r a).card ≤ b) :
    Fintype.card (bank M) ≤ Fintype.card A * 3^b + 1 := by
  apply hr.count.trans
  gcongr
  simpa using sum_le_sum (s := (univ : Finset A)) fun a _ =>
    Nat.pow_le_pow_right (by decide : 0 < 3) (hb a)

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
