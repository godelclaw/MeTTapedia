import MettapediaFourColor.LocalLadderRow

/-! The starting state saturates every rung and crossbar. Precisely the posts are free. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def initial : V k → F2
  | .inl (t,_) => if t.val % 2 = 0 then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

@[simp] theorem initial_post (b q : Bool) (x : X k) : initial (post b q x) = 0 := rfl
@[simp] theorem initial_tie (b q : Bool) (y : Y k) : initial (tie b q y) = 1 := rfl
@[simp] theorem initial_cap (b : Bool) (j : I k) : initial (cap b j) = 0 := rfl
@[simp] theorem initial_foot (b q : Bool) (i : J k) : initial (foot b q i) = 1 := by
  cases b <;> simp [foot,bar,endAt,initial,h]
@[simp] theorem initial_line (b : Bool) (t : Row k) (j : I k) :
    initial (line b t j) = if t.val % 2 = 0 then 1 else 0 := by
  simp only [line,bar,initial,index_parity]

theorem clean_line (b : Bool) {t u : Row k} (a : t.val + 1 = u.val) (j : I k) :
    initial (line b t j) ≠ initial (line b u j) := by
  simp only [initial_line]
  split_ifs <;> first | omega | decide

theorem clean_post (b q : Bool) (x : X k) (i : T) :
    initial (port (post b q x) i) = 1 := by
  simp only [post,port]
  split_ifs <;> simp

theorem clean_up (t : Row k) (j : I k) :
    initial (bar t j) ≠ initial (up t j) := by
  by_cases z : t.val = 0
  · simp [up,z,bar,initial,cap,post,-Fin.val_eq_zero_iff]
  let u : Row k := ⟨t.val-1,by omega⟩
  have a : u.val + 1 = t.val := by simp only [u]; omega
  change initial (bar t j) ≠ initial (port (bar t j) 0)
  rw [port_up a]
  exact (clean_line false a j).symm

theorem clean_down (t : Row k) (j : I k) :
    initial (bar t j) ≠ initial (down t j) := by
  by_cases z : t.val = h k
  · have u : t = endAt k true := Fin.ext z
    subst t
    change initial (bar _ _) ≠ initial (port (bar (endAt k true) j) (endSlot true))
    rw [tip,initial_cap]
    have e : h k % 2 = 0 := by unfold h; omega
    simp [initial,bar,endAt,e]
  let u : Row k := ⟨t.val+1,by omega⟩
  have a : t.val + 1 = u.val := rfl
  change initial (bar t j) ≠ initial (port (bar t j) 2)
  rw [port_down a]
  exact clean_line false a j

theorem chosen {v : V k} {i : T} (a : initial v = initial (port v i)) : i = 1 := by
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · fin_cases i
    · exact (clean_up t j a).elim
    · rfl
    exact (clean_down t j a).elim
  · change initial (post b q x) = initial (port (post b q x) i) at a
    simp at a
    exact (zero_ne_one (a.trans (clean_post b q x i))).elim
  fin_cases i <;> simp_all [port,initial,post]

def start (k : ℕ) := req (graph k) initial

theorem stable_start (k : ℕ) : Good (graph k) initial := by
  refine ⟨fun _ _ e => e.1,?_⟩
  rintro v _ _ ⟨⟨i,rfl⟩,a⟩ ⟨⟨j,rfl⟩,b⟩
  rw [chosen a,chosen b]

def origin (k : ℕ) : Actual (graph k) := root ⟨initial,stable_start k⟩

theorem free (b q : Bool) (x : X k) : Free (start k) (post b q x) := by
  rintro _ ⟨⟨i,rfl⟩,e⟩
  rw [initial_post,clean_post] at e
  exact zero_ne_one e

theorem no_extra {M : SimpleGraph (V k)} {p : V k → F2} (s : State (graph k) M p)
    (a : ∀ t j, M.Adj (bar t j) (bar t (mate t j)))
    (d : ∀ b q y, M.Adj (tie b q y) (tie b (!q) y)) :
    M = start k := by
  have cap_free (b q : Bool) (x : X k) : Free M (post b q x) := by
    intro w e
    have ne (v) (l : M.Adj w v) : v = post b q x := s.unique l e.symm
    rcases w with ⟨t,j⟩|⟨u,r,z⟩|⟨u,r,y⟩
    · simpa [bar,post] using ne _ (a t j)
    · obtain ⟨i,h⟩ := s.sub e
      have z := clean_post b q x i
      rw [h] at z
      exact zero_ne_one z
    simpa [tie,post] using ne _ (d u r y)
  ext w v
  rcases w with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · exact ⟨fun e => (s.unique (a t j) e) ▸
      (show (start k).Adj (bar t j) (bar t (mate t j)) from ⟨rung _ _,rfl⟩),
      fun e => ((stable_start k).unique ⟨rung t j,rfl⟩ e) ▸ a t j⟩
  · exact iff_of_false (cap_free b q x v) (free b q x v)
  exact ⟨fun e => (s.unique (d b q y) e) ▸
    (show (start k).Adj (tie b q y) (tie b (!q) y) from ⟨crossbar _ _ _,rfl⟩),
    fun e => ((stable_start k).unique ⟨crossbar b q y,rfl⟩ e) ▸ d b q y⟩

end
end FourColor.Augment.Local.Ladder
