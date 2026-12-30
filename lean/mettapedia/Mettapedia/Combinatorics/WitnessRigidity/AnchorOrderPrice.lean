import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphMenu

/-!
# A center tested at its own budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y K P V : Type*} {R : Y → Y → Prop} {g : Y → K} {p : Y → P}

def Competes [Preorder P] (R : Y → Y → Prop) (c : Y → Y → P) (y z : Y) :=
  R y z ∧ c y z ≤ c y y

def Rise [Preorder P] (R : Y → Y → Prop) (g : Y → K) (p : Y → P) :=
  ∀ y z, R y z → g y = g z → y ≠ z → p y < p z

theorem self [Preorder P] (hr : ∀ y, R y y) (c : Y → Y → P) :
    ∀ y, Competes R c y y := fun _ => ⟨hr _,le_rfl⟩

theorem rise_iff [LinearOrder P] :
    Proper (Competes R (fun _ z => p z)) g ↔ Rise R g p :=
  ⟨fun h _ _ hr he hn => lt_of_not_ge (fun hp => hn (h _ _ ⟨hr,hp⟩ he)),
    fun h _ _ hr he => by_contra (fun hn => (h _ _ hr.1 he hn).not_ge hr.2)⟩

theorem filters [Fintype Y] [LinearOrder P] (hr : ∀ y, R y y) {e : Y → V}
    (he : Function.Injective e) (p : Y → P) :
    (∃ F : K → Finset V, Anchors (Competes R (fun _ z => p z)) e F) ↔
      ∃ g : Y → K, Rise R g p := by
  rw [colors_iff (self hr _) he]
  exact exists_congr fun _ => rise_iff

theorem Rise.proper [Preorder P] (h : Rise R g p) (hr : ∀ y z, R y z → R z y) :
    Proper R g := by
  intro y z hy he
  by_contra hn
  exact (h _ _ hy he hn).asymm (h _ _ (hr _ _ hy) he.symm (Ne.symm hn))

theorem Rise.le [Preorder P] (h : Rise R g p) {y z} (hr : R y z) (hg : g y = g z) :
    p y ≤ p z := by
  by_cases hh : y = z
  · rw [hh]
  exact (h _ _ hr hg hh).le

theorem Rise.map [Preorder P] {T : Type*} [Preorder T] (h : Rise R g p)
    {q : Y → T} (hf : ∀ y z, p y < p z → q y < q z) : Rise R g q :=
  fun _ _ hr he hn => hf _ _ (h _ _ hr he hn)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
