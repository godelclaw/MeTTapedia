import MettapediaFourColor.ClosedPairedFanQuotient
import MettapediaFourColor.RotationStarBypass
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# The complement of every all-hat paired fan is connected

Each end hat loses one petal and each middle hat loses two consecutive
petals. The surviving cyclic stars connect successive retained boundary
ports. This one induction works at every width; it retains actual paths
and the entire exterior, with no finite list of fan instances.
-/
namespace FourColor.ClosedFanUniformConnected

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant ClosedPairedFanQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
local instance {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    Fintype (G.neighborSet v) := Fintype.ofFinite _

variable {m : ℕ} {W : Type} {H : SimpleGraph W}
  (port : Fin (2 * m + 6) → W) (injective : Function.Injective port)
  (independent : ∀ i j : Fin (m + 3),
    ¬ H.Adj (port (hat (m := m + 2) i)) (port (hat (m := m + 2) j)))

abbrev Full := ClosedPairedFanConstant.graph (m := m + 2) (H := H) port
abbrev K := cluster (m := m + 2) port
abbrev Live := ↥((K port)ᶜ)
abbrev Remaining := (Full (H := H) port).induce (K port)ᶜ

def retained (i : Fin (m + 3)) : Fin (2 * m + 6) := ⟨2 * i.val,by omega⟩
def retainedPort (i : Fin (m + 3)) : Live port := ⟨.inl (port (retained i)),by
  rintro ⟨j,same⟩
  have value := congrArg Fin.val (injective same)
  change 2 * i.val = 2 * j.val + 1 at value
  omega⟩

include injective independent in
theorem hat_removed (i : Fin (m + 3)) (v : Vertex W (m + 2))
    (edge : (Full (H := H) port).Adj (.inl (port (hat (m := m + 2) i))) v)
    (inside : v ∈ K port) :
    (∃ j : Fin (m + 2), i = j.castSucc ∧ v = .inr (some (j,false))) ∨
    (∃ j : Fin (m + 2), i = j.succ ∧ v = .inr (some (j,true))) := by
  cases v with
  | inl w =>
    obtain ⟨j,rfl⟩ := inside
    exact (independent i j edge).elim
  | inr p =>
    cases p with
    | none =>
      change port (hat (m := m + 2) i) = port (tip (m := m + 2)) ∨
        port (hat (m := m + 2) i) = port (tip (m := m + 2)) ∨
        port (hat (m := m + 2) i) = port (tip (m := m + 2)) at edge
      have same : port (hat (m := m + 2) i) = port (tip (m := m + 2)) := by tauto
      have value := congrArg Fin.val (injective same)
      change 2 * i.val + 1 = 0 at value
      omega
    | some p =>
      rcases p with ⟨j,b⟩
      cases b
      · change port (hat (m := m + 2) i) = port (hat j.castSucc) ∨
          port (hat (m := m + 2) i) = port (free j) ∨
          (j.val = 0 ∧ port (hat (m := m + 2) i) = port (tip (m := m + 2))) at edge
        rcases edge with same | same | ⟨_,same⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * j.val + 1 at value
          exact Or.inl ⟨j,Fin.ext (by change i.val = j.val; omega),rfl⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * j.val + 2 at value
          omega
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 0 at value
          omega
      · change port (hat (m := m + 2) i) = port (hat j.succ) ∨
          port (hat (m := m + 2) i) = port (free j) ∨
          (j.val + 1 = m + 2 ∧ port (hat (m := m + 2) i) = port (tip (m := m + 2))) at edge
        rcases edge with same | same | ⟨_,same⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * (j.val + 1) + 1 at value
          exact Or.inr ⟨j,Fin.ext (by change i.val = j.val + 1; omega),rfl⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * j.val + 2 at value
          omega
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 0 at value
          omega

variable (data : Data (Full (H := H) port))

def MiddleFacial : Prop := ∀ (i : Fin (m + 3)) (_left : 0 < i.val) (right : i.val < m + 2),
  Corner data (.inl (port (hat (m := m + 2) i)))
    (.inr (some (⟨i.val,right⟩,false)))
    (.inr (some (⟨i.val - 1,by omega⟩,true)))

variable [Finite W] (tri : Triangular data) (cyclic : data.IsVertexwiseCyclic)

include injective independent tri cyclic in
theorem hat_paths (middle : MiddleFacial port data) (i : Fin (m + 3)) (u v : Live port)
    (hu : (Full (H := H) port).Adj (.inl (port (hat (m := m + 2) i))) u.val)
    (hv : (Full (H := H) port).Adj (.inl (port (hat (m := m + 2) i))) v.val) :
    (Remaining (H := H) port).Reachable u v := by
  by_cases first : i.val = 0
  · have index : i = 0 := Fin.ext first
    subst i
    let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port (hat (m := m + 2) 0)),.inr (some (0,false))),Or.inl rfl⟩
    apply RotationStarBypass.one data tri cyclic (K port) base _ u v hu hv
    intro w edge
    constructor
    · intro inside
      rcases hat_removed port injective independent 0 w edge inside with ⟨j,same,rfl⟩ |
        ⟨j,same,rfl⟩
      · have value := congrArg Fin.val same
        have atZero : j = 0 := Fin.ext (by
          simpa only [Fin.val_zero,Fin.val_castSucc] using value.symm)
        subst j
        rfl
      · have value := congrArg Fin.val same
        simp only [Fin.val_zero,Fin.val_succ] at value
        omega
    · rintro rfl
      trivial
  by_cases last : i.val = m + 2
  · let j : Fin (m + 2) := ⟨m + 1,by omega⟩
    have same : i = j.succ := Fin.ext (by dsimp [j]; omega)
    let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port (hat (m := m + 2) i)),.inr (some (j,true))),Or.inl (congrArg port
        (congrArg (hat (m := m + 2)) same))⟩
    apply RotationStarBypass.one data tri cyclic (K port) base _ u v hu hv
    intro w edge
    constructor
    · intro inside
      rcases hat_removed port injective independent i w edge inside with ⟨k,index,rfl⟩ |
        ⟨k,index,rfl⟩
      · have value := congrArg Fin.val index
        have := k.isLt
        simp only [Fin.val_castSucc] at value
        omega
      · have value := congrArg Fin.val index
        have equal : k = j := Fin.ext (by dsimp [j]; simp only [Fin.val_succ] at value; omega)
        subst k
        rfl
    · rintro rfl
      trivial
  · have left : 0 < i.val := by omega
    have right : i.val < m + 2 := by have := i.isLt; omega
    let a : Fin (m + 2) := ⟨i.val - 1,by omega⟩
    let b : Fin (m + 2) := ⟨i.val,right⟩
    have before : i = a.succ := Fin.ext (by dsimp [a]; omega)
    let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port (hat (m := m + 2) i)),.inr (some (a,true))),Or.inl (congrArg port
        (congrArg (hat (m := m + 2)) before))⟩
    apply RotationStarBypass.two data tri cyclic (K port) base (.inr (some (b,false)))
      (middle i left right) _ u v hu hv
    intro w edge
    constructor
    · intro inside
      rcases hat_removed port injective independent i w edge inside with ⟨k,index,rfl⟩ |
        ⟨k,index,rfl⟩
      · have value := congrArg Fin.val index
        have equal : k = b := Fin.ext (by dsimp [b]; exact value.symm)
        subst k
        exact Or.inr rfl
      · have value := congrArg Fin.val index
        have equal : k = a := Fin.ext (by dsimp [a]; simp only [Fin.val_succ] at value; omega)
        subst k
        exact Or.inl rfl
    · rintro (rfl | rfl) <;> trivial

include injective independent tri cyclic in
theorem port_to_root (middle : MiddleFacial port data)
    (edges : ∀ i : Fin (2 * m + 5), H.Adj (port i.castSucc) (port i.succ))
    (i : Fin (m + 3)) : (Remaining (H := H) port).Reachable
      (retainedPort port injective i) (retainedPort port injective 0) := by
  have reaches (k : ℕ) : ∀ bound : k < m + 3,
      (Remaining (H := H) port).Reachable
        (retainedPort port injective ⟨k,bound⟩) (retainedPort port injective 0) := by
    induction k with
    | zero => intro bound; exact .refl _
    | succ k ih =>
      intro bound
      let j : Fin (m + 3) := ⟨k,by omega⟩
      have first := (edges (⟨2 * k,by omega⟩ : Fin (2 * m+5))).symm
      have second := edges (⟨2 * k + 1,by omega⟩ : Fin (2 * m+5))
      have step := hat_paths port injective independent data tri cyclic middle j
        (retainedPort port injective ⟨k + 1,bound⟩) (retainedPort port injective j)
        second first
      exact step.trans (ih (by omega))
  exact reaches i.val i.isLt

include injective independent tri cyclic in
theorem connected (ambient : (Full (H := H) port).Connected)
    (middle : MiddleFacial port data)
    (edges : ∀ i : Fin (2 * m + 5), H.Adj (port i.castSucc) (port i.succ)) :
    (Remaining (H := H) port).Connected := by
  apply ConnectedRegionBoundary.connected (Full (H := H) port) (K port)ᶜ
    (retainedPort port injective 0) ambient
  intro u dead v edge
  have inside : u ∈ K port := by by_contra live; exact dead live
  rcases v with ⟨v,kept⟩
  cases v with
  | inr p => exact (kept True.intro).elim
  | inl w =>
    cases u with
    | inl z =>
      obtain ⟨i,rfl⟩ := inside
      have anchor := (edges (⟨2 * i.val,by omega⟩ : Fin (2 * m+5))).symm
      have path := hat_paths port injective independent data tri cyclic middle i ⟨.inl w,kept⟩
        (retainedPort port injective i) edge anchor
      exact path.trans (port_to_root port injective independent data tri cyclic middle edges i)
    | inr p =>
      cases p with
      | none =>
        change w = port (tip (m := m + 2)) ∨ w = port (tip (m := m + 2)) ∨
          w = port (tip (m := m + 2)) at edge
        have same : w = port (tip (m := m + 2)) := by tauto
        have equal : (⟨.inl w,kept⟩ : Live port) = retainedPort port injective 0 := by
          apply Subtype.ext
          exact congrArg Sum.inl same
        rw [equal]
      | some p =>
        rcases p with ⟨i,b⟩
        cases b
        all_goals rcases edge with hat | free | ⟨_,tip⟩
        all_goals first
          | exact (kept ⟨_,hat⟩).elim
          | have equal : (⟨.inl w,kept⟩ : Live port) =
                retainedPort port injective i.succ := by
              apply Subtype.ext
              exact congrArg Sum.inl free
            rw [equal]
            exact port_to_root port injective independent data tri cyclic middle edges i.succ
          | have equal : (⟨.inl w,kept⟩ : Live port) =
                retainedPort port injective 0 := by
              apply Subtype.ext
              exact congrArg Sum.inl tip
            rw [equal]

end
end FourColor.ClosedFanUniformConnected
