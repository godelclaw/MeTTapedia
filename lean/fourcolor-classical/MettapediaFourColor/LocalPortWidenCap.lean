import MettapediaFourColor.LocalPortWidenThread

/-!
# Any odd ring with the same colour in alternate positions except at one gap
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A capped ring touches the outside at the two ends of each gap. -/
def Cap {k : ℕ} [NeZero k] (g : Fin k → Ink) (h : Ink) (r : Fin k → Ink) :=
  ∀ i, r i ≠ h ∧ r i ≠ g i ∧ r i ≠ g (i+1) ∧ r i ≠ r (i+1)

/-- The alternating positions have colour h. The last two
positions have distinct colours, both different from h. -/
def OneGap (n : ℕ) (g : Fin (2 * n + 3) → Ink) (h : Ink) :=
  (∀ i, i ≤ n → ∀ j, (j : Fin (2 * n + 3)).val = 2*i → g j = h) ∧
  h ≠ g ⟨2 * n + 1,by omega⟩ ∧ h ≠ g ⟨2 * n + 2,by omega⟩ ∧
  g ⟨2 * n + 1,by omega⟩ ≠ g ⟨2 * n + 2,by omega⟩

theorem cap {n : ℕ} {g : Fin (2 * n + 3) → Ink} {h : Ink} (a : OneGap n g h) :
    ∃ r, Cap g h r := by
  let d := g ⟨2 * n + 1,by omega⟩
  let e := g ⟨2 * n + 2,by omega⟩
  obtain ⟨hd,he,de⟩ : h ≠ d ∧ h ≠ e ∧ d ≠ e := a.2
  obtain ⟨c,cd,ce,ch⟩ := third_ink hd he de
  let x (i : ℕ) := if b : i < n then g ⟨2*i+1,by omega⟩ else h
  obtain ⟨u,v,start,stop,whole⟩ := thread h x de n
  let r (i : Fin (2 * n + 3)) := if i.val = 2*n then e else if i.val = 2 * n + 1 then c else
    if i.val = 2 * n + 2 then d else if i.val % 2 = 0 then u (i.val / 2) else v (i.val / 2+1)
  have even (i) (b : i < n) (j : Fin (2 * n + 3)) (ij : j.val = 2*i) :
      r j = u i := by
    simp only [r,ij, ite_eq_right (show 2*i ≠ 2*n by omega),
      ite_eq_right (show 2*i ≠ 2 * n + 1 by omega),
      ite_eq_right (show 2*i ≠ 2 * n + 2 by omega), ite_eq_left (show 2*i % 2 = 0 by omega),
      show 2*i/2 = i by omega]
  have odd (i) (b : i < n) (j : Fin (2 * n + 3)) (ij : j.val = 2*i+1) :
      r j = v (i+1) ∧ g j = x i := by
    constructor
    · simp only [r,ij, ite_eq_right (show 2*i+1 ≠ 2*n by omega),
        ite_eq_right (show 2*i+1 ≠ 2 * n + 1 by omega),
        ite_eq_right (show 2*i+1 ≠ 2 * n + 2 by omega),
        ite_eq_right (show (2*i+1) % 2 ≠ 0 by omega),show (2*i+1)/2 = i by omega]
    · rw [show x i = g ⟨2*i+1,by omega⟩ from dite_eq_left b]
      exact congrArg g (Fin.ext ij)
  have last (j : Fin (2 * n + 3)) (eq : j.val = 2*n) : r j = e := by simp [r,eq]
  have dside (j : Fin (2 * n + 3)) (eq : j.val = 2 * n + 1) : r j = c ∧ g j = d :=
    ⟨by simp [r,eq],congrArg g (Fin.ext eq)⟩
  have eside (j : Fin (2 * n + 3)) (eq : j.val = 2 * n + 2) : r j = d ∧ g j = e :=
    ⟨by simp [r,eq],congrArg g (Fin.ext eq)⟩
  have next (i) (b : i ≤ n) (j : Fin (2 * n + 3)) (ij : j.val = 2*i) : v i ≠ r j := by
    rcases b.eq_or_lt with rfl|b
    · rw [last j ij]
      exact stop
    rw [even i b j ij]
    exact (whole i b).2.2.2.2.2.1.symm
  refine ⟨r,fun j => ?_⟩
  by_cases b : j.val < 2 * n + 2
  · have s : (j+1).val = j.val + 1 := Fin.val_add_one_of_lt' (by omega)
    by_cases small : j.val < 2*n
    · let i := j.val / 2
      have l : i < n := by omega
      obtain ⟨uh,vh,ux,vx,uv,_,_⟩ := whole i l
      rcases (show j.val = 2*i ∨ j.val = 2*i+1 by omega) with f|f
      · obtain ⟨rj,gj⟩ := odd i l (j+1) (by omega)
        rw [even i l j f,a.1 i l.le j f,rj,gj]
        exact ⟨uh,uh,ux,uv⟩
      obtain ⟨rj,gj⟩ := odd i l j f
      rw [rj,gj,a.1 (i+1) l (j+1) (by omega)]
      exact ⟨vh,vx,vh,next _ l (j+1) (by omega)⟩
    rcases (show j.val = 2*n ∨ j.val = 2 * n + 1 by omega) with f|f
    · obtain ⟨u,w⟩ := dside (j+1) (by omega)
      rw [last j f,a.1 n le_rfl j f,u,w]
      exact ⟨he.symm,he.symm,de.symm,ce.symm⟩
    obtain ⟨u,w⟩ := dside j f
    obtain ⟨k,t⟩ := eside (j+1) (by omega)
    rw [u,w,k,t]
    exact ⟨ch,cd,ce,cd⟩
  obtain ⟨u,w⟩ := eside j (by omega)
  have zero : (j+1).val = 0 := by
    rw [Fin.val_add_one, ite_eq_left (show j = Fin.last (2 * n + 2) by
      exact Fin.ext (by rw [Fin.val_last]; omega))]
  rw [u,w,a.1 0 (Nat.zero_le n) _ zero]
  exact ⟨hd.symm,de,hd.symm,start ▸ next 0 (Nat.zero_le n) _ zero⟩

end
end FourColor.Augment.Local.Port.Vertex.Widen
