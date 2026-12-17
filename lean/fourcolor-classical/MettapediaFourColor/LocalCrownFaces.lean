import MettapediaFourColor.LocalCrownMap

/-!
# Labelling faces without unfolding the cyclic cover

The two ends of the slit are faces 19 and 20. The intermediate
faces, 1 and 8, cross the seam and back. Adjust the sheet number
on one bank of these two faces. All other faces retain their
original sheet number.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def zone (x : X) (j : Fin 3) : Fin 21 :=
  let column : ℕ := if j = 0 then
    1412141316162015141413161612201511131310092020111107060905040803060204031900
  else if j = 1 then
    1718151413181220111316091220151114061009120408030706100504080307020501190201
  else
    1817171818121717150710100905080807070602050504080319020200010119190000010019
  ⟨column / 100^x.val % 100 % 21,Nat.mod_lt _ (by decide)⟩

def bank (f : Fin 21) (x : X) : Bool :=
  if f = 1 then decide (x = 2 ∨ x = 7) else
  if f = 8 then decide (x = 7 ∨ x = 14 ∨ x = 22 ∨ x = 23) else false

theorem separate_zones : ∀ x j, zone x j ≠ zone (port x j) (back x j) := by decide +kernel

theorem follow : ∀ x j,
    let y := port x j
    let f := zone x j
    zone y (finRotate 3 (back x j)) = f ∧
    (19 ≤ f.val ∨
      across x y ∧ bank f x = true ∧ bank f y = false ∨
      across y x ∧ bank f x = false ∧ bank f y = true ∨
      ¬across x y ∧ ¬across y x ∧ bank f x = bank f y) := by decide +kernel

theorem seed (f : Fin 21) : ∃ x j, zone x j = f := by
  let a (i : Fin 21) : X :=
    ⟨150032302522211917131110070605040302010000 / 100^i.val % 100 % 38,
      Nat.mod_lt _ (by decide)⟩
  let b (i : Fin 21) : Fin 3 :=
    ⟨201020000010001000100000100010000010100 / 100^i.val % 100 % 3,
      Nat.mod_lt _ (by decide)⟩
  exact ⟨a f,b f,(show ∀ i, zone (a i) (b i) = i by unfold a b; decide +kernel) f⟩

variable {I : Type} (σ : Equiv.Perm I)
abbrev Tag (I : Type) := Bool ⊕ Fin 19 × I

def tag (f : Fin 21) (i : I) : Tag I :=
  if h : f.val < 19 then .inr (⟨f.val,h⟩,i) else .inl (decide (f.val = 20))

def readTag : Tag I → Fin 21
  | .inl false => 19
  | .inl true => 20
  | .inr (r,_) => ⟨r.val,by omega⟩

theorem read_tag (f : Fin 21) (i : I) : readTag (tag f i) = f := by
  unfold tag
  split
  · rfl
  by_cases a : f.val = 20
  · simp only [a,decide_true,readTag]
    omega
  simp only [a,decide_false,readTag]
  omega

def label (d : D I) : Tag I :=
  let f := zone d.1.2 d.2
  tag f (if bank f d.1.2 then σ d.1.1 else d.1.1)

theorem invariant (d : D I) : label σ (spin I (opposite σ d)) = label σ d := by
  obtain ⟨⟨i,x⟩,j⟩ := d
  let y := port x j
  let f := zone x j
  let k := finRotate 3 (back x j)
  let a := jump σ x y i
  change tag (zone y k) (if bank (zone y k) y then σ a else a) =
      tag f (if bank f x then σ i else i)
  have e : zone y k = f := (follow x j).1
  rw [e]
  rcases (follow x j).2 with t|⟨t,l,r⟩|⟨t,l,r⟩|⟨t,l,r⟩
  · simp only [tag,show ¬f.val < 19 from t.not_gt,↓reduceDIte]
  · simp [a,y,f,jump,t,l,r]
  · simp [a,y,f,jump,t,l,r,cross_once _ _ t]
  · simp [a,y,f,jump,t,l,r]

noncomputable section
attribute [local instance] Classical.propDecidable
variable [Nonempty I]

theorem onto : Function.Surjective (label σ) := by
  have lift (f : Fin 21) (i : I) : ∃ d, label σ d = tag f i := by
    obtain ⟨x,j,h⟩ := seed f
    refine ⟨((if bank f x then σ.symm i else i,x),j),?_⟩
    cases t : bank f x <;> simp [label,h,t]
  rintro (b|⟨v,i⟩)
  · cases b
    · exact lift 19 (Classical.arbitrary I)
    exact lift 20 (Classical.arbitrary I)
  obtain ⟨d,h⟩ := lift ⟨v.val,by omega⟩ i
  exact ⟨d,h.trans (by simp [tag,v.isLt])⟩

variable [Fintype I]

theorem coherent (d e : D I)
    (h : dartOrbitFace (data σ).toRotationSystem (number σ d) =
      dartOrbitFace (data σ).toRotationSystem (number σ e)) :
    label σ d = label σ e := by
  let ρ := (data σ).toRotationSystem.phi
  let L (w : (graph σ).Dart) := label σ ((number σ).symm w)
  have s (w : (graph σ).Dart) : L (ρ w) = L w := by
    obtain ⟨a,rfl⟩ := (number σ).surjective w
    simp only [L,ρ,face_step,Equiv.symm_apply_apply,invariant]
  have t : ρ.SameCycle (number σ d) (number σ e) := Quotient.exact h
  obtain ⟨n,_,b⟩ := t.exists_pow_eq'
  have all (r : ℕ) : L ((ρ ^ r) (number σ d)) = L (number σ d) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ',Equiv.Perm.mul_apply,s,ih]
  have z := all n
  rw [b] at z
  simpa only [L,Equiv.symm_apply_apply] using z.symm

theorem two_sided : OrbitFacesTwoSided (data σ).toRotationSystem := by
  intro x
  obtain ⟨⟨⟨i,v⟩,j⟩,rfl⟩ := (number σ).surjective x
  change _ ≠ dartOrbitFace (data σ).toRotationSystem (number σ ((i,v),j)).symm
  rw [reversal]
  intro e
  have d := congrArg readTag (coherent σ _ _ e)
  simp only [label,read_tag] at d
  exact separate_zones _ _ d

theorem face_bound : 2 + 19 * Fintype.card I ≤
    Fintype.card (OrbitFace (data σ).toRotationSystem) := by
  choose d h using onto σ
  have f : Function.Injective (fun t => dartOrbitFace (data σ).toRotationSystem
      (number σ (d t))) := by
    intro u v e
    exact (h u).symm.trans ((coherent σ _ _ e).trans (h v))
  simpa only [Tag,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin] using Fintype.card_le_of_injective _ f

end
end FourColor.Augment.Local.Crown
