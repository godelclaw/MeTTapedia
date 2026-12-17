import MettapediaFourColor.LocalPolarMap

/-! # Three faces at each latitude -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile

def mark : V n → T → ℕ × T
  | .inl (false,none), j => (0,j+1)
  | .inl (true,none), j => (n+2,j)
  | .inl (false,some t), j =>
    if j = 0 then (0,t) else if j = 1 then (0,t+1) else (1,t)
  | .inl (true,some t), j =>
    if j = 0 then (n+2,t+1) else if j = 1 then (n+2,t) else (n+1,t+1)
  | .inr (i,false,t), j =>
    if j = 0 then (i.val+1,t) else if j = 1 then (i.val,t+1) else (i.val+2,t)
  | .inr (i,true,t), j =>
    if j = 0 then (i.val+1,t+1) else if j = 1 then (i.val+2,t) else (i.val,t+1)

def label (d : D n) := mark d.1 d.2

theorem advance (x : V n) (j : T) :
    mark (port x j) (back x j + step (port x j)) = mark x j := by
  rcases x with ⟨b,_|t⟩|⟨i,b,t⟩
  · cases b <;> simp [port,mark,back,step,pole,arm]
  · cases b <;> fin_cases j <;> fin_cases t <;> simp [port,mark,back,step,pole,pin]
  cases b <;> fin_cases j <;>
    simp [port,mark,step,pole,back,left,right,-Fin.val_eq_zero_iff]
  all_goals split_ifs <;>
    simp [arm,pin,-Fin.val_eq_zero_iff] <;> try omega
  all_goals simp_all [pin,arm]

theorem invariant (d : D n) : label (spin n (flip d)) = label d := advance d.1 d.2

theorem different (x : V n) (j : T) :
    mark x j ≠ mark x (j + step x) := by
  have t1 : ∀ t : T, t ≠ t + 1 := by decide
  have t2 : ∀ t : T, t + 1 ≠ t := by decide
  rcases x with ⟨b,_|t⟩|⟨i,b,t⟩
  · cases b <;> fin_cases j <;> simp [mark,step,pole]
  · cases b <;> fin_cases j <;> simp [mark,step,pole,t1,t2]
  cases b <;> fin_cases j <;> simp [mark,step,pole]

theorem seed (n : ℕ) (i : Fin (n + 3)) (t : T) :
    ∃ d : D n, label d = (i.val,t) := by
  by_cases h : i.val = 0
  · exact ⟨(pole n false,t-1),by simp [label,pole,mark,h]⟩
  by_cases u : i.val = n+2
  · exact ⟨(pole n true,t),by simp [label,pole,mark,u]⟩
  exact ⟨(pin n (i.val-1) false t,0),by simp [label,pin,mark]; omega⟩

theorem coherent (d e : D n)
    (h : dartOrbitFace (data n).toRotationSystem (number n d) =
      dartOrbitFace (data n).toRotationSystem (number n e)) :
    label d = label e := by
  let ρ := (data n).toRotationSystem.phi
  let L (w : (graph n).Dart) := label ((number n).symm w)
  have s (w : (graph n).Dart) : L (ρ w) = L w := by
    obtain ⟨a,rfl⟩ := (number n).surjective w
    simp only [L,ρ,face_step,Equiv.symm_apply_apply,invariant]
  have t : ρ.SameCycle (number n d) (number n e) := Quotient.exact h
  obtain ⟨m,_,b⟩ := t.exists_pow_eq'
  have all (r : ℕ) : L ((ρ ^ r) (number n d)) = L (number n d) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ',Equiv.Perm.mul_apply,s,ih]
  have z := all m
  rw [b] at z
  simpa only [L,Equiv.symm_apply_apply] using z.symm


theorem two_sided (n : ℕ) : OrbitFacesTwoSided (data n).toRotationSystem := by
  intro x
  obtain ⟨d,rfl⟩ := (number n).surjective x
  change _ ≠ dartOrbitFace (data n).toRotationSystem (number n d).symm
  rw [reversal]
  intro e
  have a := coherent _ _ e
  have b := invariant d
  exact different (port d.1 d.2) (back d.1 d.2) (a.symm.trans b.symm)

theorem face_bound (n : ℕ) : (n + 3) * 3 ≤
    Fintype.card (OrbitFace (data n).toRotationSystem) := by
  choose d h using seed n
  have f : Function.Injective (fun t : Fin (n + 3) × T =>
      dartOrbitFace (data n).toRotationSystem (number n (d t.1 t.2))) := by
    intro u v e
    have z := Prod.mk.inj ((h u.1 u.2).symm.trans ((coherent _ _ e).trans (h v.1 v.2)))
    exact Prod.ext (Fin.ext z.1) z.2
  simpa only [T,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ f

end
end FourColor.Augment.Local.Polar
