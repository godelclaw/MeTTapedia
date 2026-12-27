import MettapediaFourColor.LocalPortLevelingDepth

/-!
# When a colour is missing, two changes on each bank suffice
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {k : ℕ} {a b : Colour} {w : Rails.Word (Fin k)}

def pool (w : Rails.Word (Fin k)) (a : Colour) (s : Bool) :=
  Finset.univ.filter fun i => w (s, i) = a

def sample (w : Rails.Word (Fin k)) (a : Colour) (s : Bool) (U : Finset (Fin k)) :=
  U ⊆ pool w a s ∧ 1 ≤ U.card ∧ U.card ≤ 2

def charge {V : Type} [DecidableEq V] (f : Rails.Port (Fin k) → V)
    (s : Bool) (U : Finset (Fin k)) (v : V) : F2 :=
  ∑ i ∈ U, if f (s, i) = v then 1 else 0

variable {V : Type} [DecidableEq V] {f : Rails.Port (Fin k) → V}

theorem internal (s : Bool) (pos : 0 < number w s a)
    (mate : ∀ i, w (s, i) = a → ∃ j, i ≠ j ∧ w (s, j) = a ∧ f (s, i) = f (s, j)) :
    ∃ U, sample w a s U ∧ U.card = 2 ∧ ∀ v, charge f s U v = 0 := by
  obtain ⟨i,u⟩ := present pos
  obtain ⟨j,n,t,e⟩ := mate i u
  refine ⟨{i,j},⟨?_,by simp [n],by simp [n]⟩,by simp [n],?_⟩
  · intro l m
    rcases Finset.mem_insert.mp m with rfl|v
    · simp [pool,u]
    rw [Finset.mem_singleton.mp v]; simp [pool,t]
  intro v
  rw [charge,Finset.sum_pair n,e]
  exact (by decide +kernel : ∀ x : F2, x+x = 0) _

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Frame G (Fin k)} {z : Sym2 V → Ink}

theorem select (g : Geometry G) (h : Proper G C.side z) (r : Shows C z w)
    (bal : Rails.Balanced w) (hi : 3 ≤ number w true a) (lo : number w true b = 0) :
    ∃ U W, sample w a true U ∧ sample w a false W ∧ U.card = W.card ∧
      ∀ v, charge (names C z a b) true U v = charge (names C z a b) false W v := by
  let tag := names C z a b
  by_cases cross : ∃ i j, w (true,i) = a ∧ w (false,j) = a ∧ tag (true,i) = tag (false,j)
  · obtain ⟨i,j,u,t,e⟩ := cross
    refine ⟨{i},{j},by simp [sample,pool,u],by simp [sample,pool,t],by simp,fun v => ?_⟩
    change charge tag _ _ _ = charge tag _ _ _
    simp only [charge,Finset.sum_singleton,e]
  have n : a ≠ b := by rintro rfl; omega
  have pick (s : Bool) (i : Fin k) (p : w (s, i) = a) :
      ∃ j, i ≠ j ∧ w (s, j) = a ∧ tag (s, i) = tag (s, j) := by
    let x := if s then a else b
    let y := if s then b else a
    have ne : x ≠ y := by cases s <;> simp [x,y,n,n.symm]
    have first : Plus x y w (s, i) := by cases s <;> simpa [Plus,x,y]
    obtain ⟨⟨d,j⟩,dif,link,last⟩ := other g h r ne _ first
    have off : number w d b = 0 := by
      cases d
      · rwa [← bal]
      exact lo
    have q : w (d,j) = a := by
      have l := absent off j
      cases s <;> simp only [x,y,ite_true,ite_false,Bool.false_eq_true] at last <;> tauto
    have path : (band C z a b).Reachable (C.src (s, i)) (C.src (d,j)) := by
      have eq : band C z x y = band C z a b := by
        cases s
        · ext; simp [band,x,y,or_comm]
        rfl
      rwa [← eq]
    have e : tag (s, i) = tag (d,j) := congrArg
      (fun t : (band C z a b).ConnectedComponent => t.out) (ConnectedComponent.sound path)
    cases s <;> cases d
    · exact ⟨j,by rintro rfl; exact dif rfl,q,e⟩
    · exact (cross ⟨j,i,q,p,e.symm⟩).elim
    · exact (cross ⟨i,j,p,q,e⟩).elim
    exact ⟨j,by rintro rfl; exact dif rfl,q,e⟩
  obtain ⟨U,u,p,x⟩ := internal true (by omega) (pick true)
  obtain ⟨W,t,q,y⟩ := internal false (by rw [← bal]; omega) (pick false)
  exact ⟨U,W,u,t,p.trans q.symm,fun v => (x v).trans (y v).symm⟩

end Leveling

end
end FourColor.Augment.Local.Port.Height
