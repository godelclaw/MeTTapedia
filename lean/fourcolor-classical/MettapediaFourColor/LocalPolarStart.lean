import MettapediaFourColor.LocalPolar

/-! # The two vacant poles and a general way to assemble a state -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

def altitude : V n → ℕ
  | .inl (false,none) => 0
  | .inl (false,some _) => 1
  | .inl (true,none) => n+4
  | .inl (true,some _) => n+3
  | .inr (i,_) => i.val+2

def start : V n → Option T
  | .inl (_,none) => none
  | .inl (_,some _) => some 1
  | .inr _ => some 0

def initial : V n → F2
  | .inl (false,none) => 0
  | .inl (true,none) => 1
  | .inl (b,some _) | .inr (_,b,_) => if b then 0 else 1

def Accept (p : V n → Option T) (s : V n → F2) :=
  ∀ v j, (p v = some j ↔ p (port v j) = some (back v j)) ∧
    (p v ≠ some j → s v ≠ s (port v j))

variable {p : V n → Option T} {s : V n → F2}

def Accept.net (a : Accept p s) : SimpleGraph (V n) where
  Adj u v := ∃ j, p u = some j ∧ port u j = v
  symm := by
    constructor
    rintro u _ ⟨j,h,rfl⟩
    exact ⟨back u j,(a u j).1.mp h,rev u j⟩
  loopless := ⟨fun _ ⟨_,_,e⟩ => no_self _ _ e⟩

theorem Accept.uses (a : Accept p s) (v : V n) (j : T) :
    a.net.Adj v (port v j) ↔ p v = some j := by
  refine ⟨?_,fun h => ⟨j,h,rfl⟩⟩
  rintro ⟨i,h,e⟩
  exact port_inj v e ▸ h

theorem Accept.legal (a : Accept p s) : State (graph n) a.net s where
  sub := by rintro u _ ⟨j,_,rfl⟩; exact hit _ _
  unique := by
    rintro v _ _ ⟨i,l,rfl⟩ ⟨j,r,rfl⟩
    rw [Option.some.inj (l.symm.trans r)]
  signs := by
    rintro u _ ⟨j,rfl⟩ e
    exact (a u j).2 (mt (a.uses u j).mpr e)

theorem Accept.free (a : Accept p s) (v : V n) : Free a.net v ↔ p v = none := by
  constructor
  · intro h
    cases t : p v with
    | none => rfl
    | some j => exact (h _ ((a.uses _ _).mpr t)).elim
  · rintro e _ ⟨_,h,_⟩
    rw [e] at h
    contradiction

theorem begins (n : ℕ) : Accept (n := n) start initial := by
  rintro (⟨b,_|t⟩|⟨i,b,t⟩) j
  · cases b <;> simp [port,start,initial,back,arm]
  · cases b <;> fin_cases j <;> simp [port,start,initial,back,pole,pin]
  cases b <;> fin_cases j <;> simp [port,start,initial,back,left,right,-Fin.val_eq_zero_iff]
  all_goals split_ifs <;> simp_all [arm,pin]

def origin (n : ℕ) : Actual (graph n) := now (begins n).legal

theorem origin_rank (n : ℕ) : value (origin n) = 2 := by
  have eq : Finset.univ.filter (Free (begins n).net) = {pole n false,pole n true} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,(begins n).free,Finset.mem_insert,
      Finset.mem_singleton]
    rcases x with ⟨b,_|t⟩|⟨i,b,t⟩
    · cases b <;> simp [start,pole]
    · simp [start,pole]
    · simp [start,pole]
  change rank (begins n).net = 2
  rw [rank,eq]
  simp [pole]

theorem near {v u : V n} (e : (graph n).Adj v u) :
    altitude v ≤ altitude u + 1 := by
  obtain ⟨j,rfl⟩ := e
  rcases v with ⟨b,_|t⟩|⟨i,b,t⟩
  · cases b <;> simp [port,altitude,arm]
  · cases b <;> fin_cases j <;> simp [port,altitude,pole,pin]
  cases b <;> fin_cases j <;> simp [port,altitude,left,right,-Fin.val_eq_zero_iff]
  all_goals split_ifs <;> simp [pin,arm,-Fin.val_eq_zero_iff] <;> omega

end
end FourColor.Augment.Local.Polar
