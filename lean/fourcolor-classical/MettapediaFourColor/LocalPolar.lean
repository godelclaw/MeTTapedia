import MettapediaFourColor.LocalCrownSphere
import MettapediaFourColor.LocalExchangeCore

/-! # A tube with three arms at either end

Each of the n+1 rows consists of three rungs. Port zero at every
rung endpoint points along an initially matched edge. The two
ends of the map are interchanged by reversing the rows and
reflecting the three rung indices. -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

abbrev T := Fin 3
abbrev V (n : ℕ) := (Bool × Option T) ⊕ Fin (n + 1) × Bool × T

def pole (n : ℕ) (b : Bool) : V n := .inl (b,none)
def arm (n : ℕ) (b : Bool) (t : T) : V n := .inl (b,some t)
def pin (n i : ℕ) (b : Bool) (t : T) : V n :=
  .inr (⟨min i n, by omega⟩,b,t)

@[simp] theorem pin_val (i : Fin (n + 1)) (b : Bool) (t : T) :
    pin n i.val b t = .inr (i,b,t) := by
  simp only [pin,min_eq_left (show i.val ≤ n by omega)]

def left (n i : ℕ) (b : Bool) (t : T) : V n :=
  if i = 0 then arm n false t else pin n (i-1) b t

def right (n i : ℕ) (b : Bool) (t : T) : V n :=
  if i = n then arm n true t else pin n (i+1) b t

def port : V n → T → V n
  | .inl (b,none), j => arm n b j
  | .inl (false,some t), j =>
    if j = 0 then pole n false else if j = 1 then pin n 0 false t else pin n 0 true (t-1)
  | .inl (true,some t), j =>
    if j = 0 then pole n true else if j = 1 then pin n n true t else pin n n false (t+1)
  | .inr (i,false,t), j =>
    if j = 0 then left n i true t else if j = 1 then pin n i true t else right n i true (t-1)
  | .inr (i,true,t), j =>
    if j = 0 then right n i false t else if j = 1 then pin n i false t else left n i false (t+1)

theorem lport {i : ℕ} (a : i ≤ n) (t j : T) :
    port (pin n i false t) j =
    if j = 0 then left n i true t else if j = 1 then pin n i true t else right n i true (t-1) := by
  simp only [pin,min_eq_left a,port]

theorem rport {i : ℕ} (a : i ≤ n) (t j : T) :
    port (pin n i true t) j =
    if j = 0 then right n i false t else if j = 1 then pin n i false t
      else left n i false (t+1) := by
  simp only [pin,min_eq_left a,port]

def back : V n → T → T
  | .inl (_,none), _ => 0
  | .inl (_,some t), j => if j = 0 then t else if j = 1 then 0 else 2
  | .inr (i,b,_), j => if j = 0 ∧ i.val = (if b then n else 0) then 1 else j

theorem rev (u : V n) (j : T) : port (port u j) (back u j) = u := by
  rcases u with ⟨b,_|t⟩|⟨i,b,t⟩
  · cases b <;> rfl
  · cases b <;> fin_cases j <;> simp [port,pin,arm,pole,back,left,right]
  have a : ∀ b t, left n (i.val+1) b t = .inr (i,b,t) := by simp [left]
  have z : i.val ≠ 0 → ∀ b t, right n (i.val-1) b t = .inr (i,b,t) := by
    intro h b t
    rw [right,ite_eq_right (by omega),Nat.sub_add_cancel (by omega),pin_val]
  cases b <;> fin_cases j
  · by_cases h : i.val = 0
    · have eq : pin n 0 false t = .inr (i,false,t) := h ▸ pin_val i false t
      simp only [port,back,h,left]
      exact eq
    simp only [port,back,h,left,ite_false,Bool.false_eq_true,and_false]
    change port (pin n (i.val-1) true t) 0 = _
    rw [rport (n := n) (i := i.val-1) (by omega)]
    exact z h false t
  · simp [back,port]
  · by_cases h : i.val = n
    · have eq : pin n n false t = .inr (i,false,t) := by simpa [pin,Fin.ext_iff] using h.symm
      simp only [port,back,h,right]
      change pin n n false (t-1+1) = _
      rwa [sub_add_cancel]
    simp only [port,back]
    change port (right n i.val true (t-1)) 2 = _
    rw [right,ite_eq_right h,rport (n := n) (i := i.val+1) (by omega)]
    simp [a]
  · by_cases h : i.val = n
    · have eq : pin n n true t = .inr (i,true,t) := by
        simpa [pin,Fin.ext_iff] using h.symm
      simp only [port,back,h,right,ite_true]
      exact eq
    simp only [port,back,h,right,ite_true,ite_false,and_false]
    change port (pin n (i.val+1) false t) 0 = _
    rw [lport (n := n) (i := i.val+1) (by omega)]
    exact a true t
  · simp [back,port]
  · by_cases h : i.val = 0
    · have eq : pin n 0 true t = .inr (i,true,t) := h ▸ pin_val i true t
      simp only [port,back,h,left]
      change pin n 0 true (t+1-1) = _
      rwa [add_sub_cancel_right]
    simp only [port,back]
    change port (left n i.val false (t+1)) 2 = _
    rw [left,ite_eq_right h,lport (n := n) (i := i.val-1) (by omega)]
    simp [z h]

theorem no_self (u : V n) (j : T) : port u j ≠ u := by
  rcases u with ⟨b,_|t⟩|⟨i,b,t⟩
  · simp [port,arm]
  · cases b <;> fin_cases j <;> simp [port,pole,pin]
  cases b <;> fin_cases j <;> simp [port,left,right, -Fin.val_eq_zero_iff] <;>
    split_ifs <;> simp [pin,arm,Fin.ext_iff]

theorem port_inj (u : V n) : Function.Injective (port u) := by
  have h : port u 0 ≠ port u 1 ∧ port u 0 ≠ port u 2 ∧ port u 1 ≠ port u 2 := by
    rcases u with ⟨b,_|t⟩|⟨i,b,t⟩
    · simp [port,arm]
    · cases b <;> simp [port,pole,pin]
    cases b <;> simp [port,left,right, -Fin.val_eq_zero_iff] <;>
      split_ifs <;> simp [pin,arm,Fin.ext_iff] <;> omega
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact fun _ => rfl
    | exact fun e => (h.1 e).elim
    | exact fun e => (h.2.1 e).elim
    | exact fun e => (h.2.2 e).elim
    | exact fun e => (h.1 e.symm).elim
    | exact fun e => (h.2.1 e.symm).elim
    | exact fun e => (h.2.2 e.symm).elim

def graph (n : ℕ) : SimpleGraph (V n) where
  Adj u v := ∃ j, port u j = v
  symm := by constructor; rintro u _ ⟨j,rfl⟩; exact ⟨back u j,rev u j⟩
  loopless := ⟨fun _ ⟨j,h⟩ => no_self _ _ h⟩

theorem hit (u : V n) (j : T) : (graph n).Adj u (port u j) := ⟨j,rfl⟩

end
end FourColor.Augment.Local.Polar
