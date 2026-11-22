import MettapediaFourColor.ClosedFanRetainedHatQuotient
import MettapediaFourColor.RotationStarBypass
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# Every retained-hat fan has a connected complete complement

Selected end and middle hats admit surviving cyclic-star bypasses. These
paths join successive free ports to the common tip. The final retained
hat joins the tip by its actual edge. Ambient connectedness then joins
every surviving exterior vertex. The number of pairs is arbitrary.
-/
namespace FourColor.RetainedHatUniformConnected

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant ClosedFanRetainedHatQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
local instance {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    Fintype (G.neighborSet v) := Fintype.ofFinite _

variable {m : ℕ} {W : Type} {H : SimpleGraph W}
  (port : Fin (2 * m + 6) → W) (injective : Function.Injective port)
  (independent : ∀ i j : Fin (m + 2),
    ¬ H.Adj (port (hat (m := m + 2) i.castSucc)) (port (hat (m := m + 2) j.castSucc)))

abbrev Full := ClosedPairedFanConstant.graph (m := m + 2) (H := H) port
abbrev K := ClosedFanRetainedHatQuotient.cluster (k := m + 1) port
abbrev Live := ↥((K port)ᶜ)
abbrev Remaining := (Full (H := H) port).induce (K port)ᶜ

def retained (i : Fin (m + 3)) : Fin (2 * m + 6) := ⟨2 * i.val,by omega⟩
def retainedPort (i : Fin (m + 3)) : Live port := ⟨.inl (port (retained i)),by
  rintro ⟨j,same⟩
  have value := congrArg Fin.val (injective same)
  change 2 * i.val = 2 * j.val + 1 at value
  omega⟩

def lastPort : Live port := ⟨.inl (port (hat (m := m + 2) (Fin.last (m + 2)))),by
  rintro ⟨j,same⟩
  have value := congrArg Fin.val (injective same)
  change 2 * (m + 2) + 1 = 2 * j.val + 1 at value
  have := j.isLt
  omega⟩

include injective independent in
theorem hat_removed (i : Fin (m + 2)) (v : Vertex W (m + 2))
    (edge : (Full (H := H) port).Adj (.inl (port (hat (m := m + 2) i.castSucc))) v)
    (inside : v ∈ K port) :
    (∃ j : Fin (m + 2), i = j ∧ v = .inr (some (j,false))) ∨
    (∃ j : Fin (m + 2), i.val = j.val + 1 ∧ v = .inr (some (j,true))) := by
  cases v with
  | inl w =>
    obtain ⟨j,rfl⟩ := inside
    exact (independent i j edge).elim
  | inr p =>
    cases p with
    | none =>
      change port (hat (m := m + 2) i.castSucc) = port (tip (m := m + 2)) ∨
        port (hat (m := m + 2) i.castSucc) = port (tip (m := m + 2)) ∨
        port (hat (m := m + 2) i.castSucc) = port (tip (m := m + 2)) at edge
      have same : port (hat (m := m + 2) i.castSucc) = port (tip (m := m + 2)) := by tauto
      have value := congrArg Fin.val (injective same)
      change 2 * i.val + 1 = 0 at value
      omega
    | some p =>
      rcases p with ⟨j,b⟩
      cases b
      · change port (hat (m := m + 2) i.castSucc) = port (hat j.castSucc) ∨
          port (hat (m := m + 2) i.castSucc) = port (free j) ∨
          (j.val = 0 ∧ port (hat (m := m + 2) i.castSucc) = port (tip (m := m + 2))) at edge
        rcases edge with same | same | ⟨_,same⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * j.val + 1 at value
          exact Or.inl ⟨j,Fin.ext (by omega),rfl⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * j.val + 2 at value
          omega
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 0 at value
          omega
      · change port (hat (m := m + 2) i.castSucc) = port (hat j.succ) ∨
          port (hat (m := m + 2) i.castSucc) = port (free j) ∨
          (j.val + 1 = m + 2 ∧ port (hat (m := m + 2) i.castSucc) = port (tip (m := m + 2))) at edge
        rcases edge with same | same | ⟨_,same⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * (j.val + 1) + 1 at value
          exact Or.inr ⟨j,by omega,rfl⟩
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 2 * j.val + 2 at value
          omega
        · have value := congrArg Fin.val (injective same)
          change 2 * i.val + 1 = 0 at value
          omega

variable (data : Data (Full (H := H) port))

def MiddleFacial : Prop := ∀ (i : Fin (m + 2)) (_left : 0 < i.val),
  Corner data (.inl (port (hat (m := m + 2) i.castSucc)))
    (.inr (some (i,false))) (.inr (some (⟨i.val - 1,by have := i.isLt; omega⟩,true)))

variable [Finite W] (tri : Triangular data) (cyclic : data.IsVertexwiseCyclic)

include injective independent tri cyclic in
theorem hat_paths (middle : MiddleFacial port data) (i : Fin (m + 2)) (u v : Live port)
    (hu : (Full (H := H) port).Adj (.inl (port (hat (m := m + 2) i.castSucc))) u.val)
    (hv : (Full (H := H) port).Adj (.inl (port (hat (m := m + 2) i.castSucc))) v.val) :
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
      · subst j
        rfl
      · simp only [Fin.val_zero] at same
        omega
    · rintro rfl
      trivial
  · have left : 0 < i.val := by omega
    let a : Fin (m + 2) := ⟨i.val - 1,by have := i.isLt; omega⟩
    have before : i.castSucc = a.succ := Fin.ext (by dsimp [a]; omega)
    let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port (hat (m := m + 2) i.castSucc)),.inr (some (a,true))),
        Or.inl (congrArg port (congrArg (hat (m := m + 2)) before))⟩
    apply RotationStarBypass.two data tri cyclic (K port) base (.inr (some (i,false)))
      (middle i left) _ u v hu hv
    intro w edge
    constructor
    · intro inside
      rcases hat_removed port injective independent i w edge inside with ⟨j,index,rfl⟩ |
        ⟨j,index,rfl⟩
      · subst j
        exact Or.inr rfl
      · have equal : j = a := Fin.ext (by dsimp [a]; omega)
        subst j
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
      let j : Fin (m + 2) := ⟨k,by omega⟩
      have first := (edges (⟨2 * k,by omega⟩ : Fin (2 * m + 5))).symm
      have second := edges (⟨2 * k + 1,by omega⟩ : Fin (2 * m + 5))
      have step := hat_paths port injective independent data tri cyclic middle j
        (retainedPort port injective ⟨k + 1,bound⟩) (retainedPort port injective j.castSucc)
        second first
      exact step.trans (ih (by omega))
  exact reaches i.val i.isLt

include injective independent tri cyclic in
theorem connected (ambient : (Full (H := H) port).Connected)
    (middle : MiddleFacial port data)
    (edges : ∀ i : Fin (2 * m + 5), H.Adj (port i.castSucc) (port i.succ))
    (tipLast : H.Adj (port (tip (m := m + 2))) (port (hat (Fin.last (m + 2))))) :
    (Remaining (H := H) port).Connected := by
  have lastRoot : (Remaining (H := H) port).Reachable
      (lastPort port injective) (retainedPort port injective 0) :=
    (show (Remaining (H := H) port).Adj (lastPort port injective)
      (retainedPort port injective 0) from tipLast.symm).reachable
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
      have anchor := (edges (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5))).symm
      have path := hat_paths port injective independent data tri cyclic middle i ⟨.inl w,kept⟩
        (retainedPort port injective i.castSucc) edge anchor
      exact path.trans (port_to_root port injective independent data tri cyclic middle edges
        i.castSucc)
    | inr p =>
      cases p with
      | none =>
        change w = port (tip (m := m + 2)) ∨ w = port (tip (m := m + 2)) ∨
          w = port (tip (m := m + 2)) at edge
        have same : w = port (tip (m := m + 2)) := by tauto
        have equal : (⟨.inl w,kept⟩ : Live port) = retainedPort port injective 0 :=
          Subtype.ext (congrArg Sum.inl same)
        rw [equal]
      | some p =>
        rcases p with ⟨i,b⟩
        have freeRoot (same : w = port (free (m := m + 2) i)) :
            (Remaining (H := H) port).Reachable ⟨.inl w,kept⟩ (retainedPort port injective 0) := by
          have equal : (⟨.inl w,kept⟩ : Live port) = retainedPort port injective i.succ :=
            Subtype.ext (congrArg Sum.inl same)
          rw [equal]
          exact port_to_root port injective independent data tri cyclic middle edges i.succ
        have tipRoot (same : w = port (tip (m := m + 2))) :
            (Remaining (H := H) port).Reachable ⟨.inl w,kept⟩ (retainedPort port injective 0) := by
          have equal : (⟨.inl w,kept⟩ : Live port) = retainedPort port injective 0 :=
            Subtype.ext (congrArg Sum.inl same)
          rw [equal]
        cases b
        · rcases edge with atHat | atFree | ⟨_,atTip⟩
          · exact (kept ⟨i,atHat⟩).elim
          · exact freeRoot atFree
          · exact tipRoot atTip
        · rcases edge with atHat | atFree | ⟨_,atTip⟩
          · by_cases last : i.val + 1 = m + 2
            · have index : i.succ = Fin.last (m + 2) := Fin.ext last
              have same : w = port (hat (m := m + 2) (Fin.last (m + 2))) := by rwa [index] at atHat
              have equal : (⟨.inl w,kept⟩ : Live port) = lastPort port injective :=
                Subtype.ext (congrArg Sum.inl same)
              rw [equal]
              exact lastRoot
            · let j : Fin (m + 2) := ⟨i.val + 1,by have := i.isLt; omega⟩
              have index : j.castSucc = i.succ := Fin.ext rfl
              exact (kept ⟨j,by rw [index]; exact atHat⟩).elim
          · exact freeRoot atFree
          · exact tipRoot atTip

end
end FourColor.RetainedHatUniformConnected
