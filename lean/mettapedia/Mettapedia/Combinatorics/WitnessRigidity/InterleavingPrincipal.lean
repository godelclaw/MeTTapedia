import Mettapedia.Combinatorics.WitnessRigidity.InterleavingExtremes

/-!
# A single equality test against the dual detects both kinds of principal profile
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
namespace Profile
variable {c : Profile X}

/-- A strongest guarantee, possibly containing many unavoidable outcomes. -/
def Principal (a : Profile X) :=
  ∃ p, a p ∧ ∀ q, a q → ∀ x, p x → q x

def unavoidable (a : Profile X) (x : X) := a.dual (fun t => t = x)

theorem unavoidable_iff {x : X} : a.unavoidable x ↔ ∀ p, a p → p x := by
  constructor
  · intro hx q hq
    obtain ⟨t,ht,rfl⟩ := Profile.meet hq hx
    exact ht
  intro h hn
  exact h _ hn rfl

theorem principal : a.Principal ↔ a a.unavoidable := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact a.mono (fun x hx => unavoidable_iff.mpr (fun q hq => he q hq x hx)) hp
  exact fun h => ⟨_,h,fun q hq _ hx => unavoidable_iff.mp hx q hq⟩

theorem eq_crosses : Crosses a c Eq ↔ ∀ p, a.dual p → c p := by
  constructor
  · intro hc p hp
    simpa using hc.image hp
  intro h p q hp hq
  obtain ⟨x,hx,hy⟩ := meet (h p hp) hq
  exact ⟨x,x,hx,hy,rfl⟩

theorem mirror : Crosses a a.dual Eq := eq_crosses.mpr (fun _ hp => hp)

theorem serial_eq : Serial a a.dual Eq ↔ a.Principal ∨ a.dual.Principal := by
  rw [principal,principal,Serial]
  have he (x : X) : a.dual (Eq x) = a.unavoidable x := by
    unfold unavoidable
    congr 1
    funext y
    exact propext eq_comm
  simp only [he]
  have hh (x : X) : a.dual.unavoidable x = a (fun t => t = x) := by
    rw [unavoidable,involutive]
  simp only [← hh]

end Profile

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
