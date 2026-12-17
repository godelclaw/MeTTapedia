import Mettapedia.Combinatorics.WitnessRigidity.ParityErase

/-!
# Rigidity at the optimal success probability

The generic equality transfer forces each reader to take only
sign values. A ternary affine sign is a signed literal or a constant.
Conversely, an unused bit permits deleting the corresponding output
at an exact factor two.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Observation

variable {B L : Type*} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  {S : Finset B} {A : B → L → B → F} {z : B → F} {b : B}

def IsSign {X : Type*} (f : X → F) := ∀ x, f x * f x = 1

def IsLiteral (f : (B → L → Bool) → F) : Prop :=
  ∃ c : F, c * c = 1 ∧ ((∀ x, f x = c) ∨ ∃ p : B × L, ∀ x, f x = spin F (x p.1 p.2) * c)

theorem extremal_signs (many : 8 ≤ Fintype.card L) (eq : share S A z = (1/2 : ℝ)^#S) :
    ∀ b ∈ S, IsSign (predict A z b) := by
  rw [share_prob] at eq
  intro b hb x
  have good := Interpolation.optimal_range (block_limit B many) (block_optimal B many)
    (two_values (by omega)) eq b hb x
  rw [program_value] at good
  exact good

theorem literal_of_sign (sign : IsSign (predict A z b)) : IsLiteral (predict A z b) := by
  by_cases zero : ∀ i j, A i j b = 0
  · have eq (x) : predict A z b x = z b := by
      simp [predict,reader,Finset.sum_apply,zero]
    exact ⟨z b,by simpa only [eq] using sign (fun _ _ => false),Or.inl eq⟩
  push Not at zero
  obtain ⟨i,j,nz⟩ := zero
  refine ⟨A i j b,(by decide : ∀ c : F, c ≠ 0 → c*c = 1) _ nz,Or.inr ⟨(i,j),?_⟩⟩
  intro x
  have eq := predict_change A z b x (i,j)
  have neg : ∀ t : F, -t-t = t := by decide
  rw [neg] at eq
  have ne : spin F (x i j) ≠ 0 := by cases x i j <;> decide
  have s : ∀ u v : F, u*u = 1 → v*v = 1 → v-u ≠ 0 → u = v-u := by decide
  exact (s _ _ (sign x) (sign _) (eq.symm ▸ mul_ne_zero ne nz)).trans eq

omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
theorem IsLiteral.sign {f : (B → L → Bool) → F} (h : IsLiteral f) : IsSign f := by
  obtain ⟨c,hc,e|⟨p,e⟩⟩ := h
  · exact fun x => by rw [e,hc]
  exact fun x => by rw [e,mul_mul_mul_comm,spin_sq,hc,one_mul]

theorem spare (free : Finset (B × L)) (many : #S < #free)
    (simple : ∀ b ∈ S, IsLiteral (predict A z b)) : ∃ p ∈ free, cut S A p.1 p.2 = 0 := by
  have pick (i : S) : ∃ p : B × L, ∀ q ≠ p, A q.1 q.2 i = 0 := by
    obtain ⟨_,_,const|⟨p,form⟩⟩ := simple _ i.property
    · have : Nonempty L := ⟨(card_pos.mp (Nat.zero_lt_of_lt many)).choose.2⟩
      refine ⟨(i,Classical.arbitrary L),?_⟩
      intro q _
      have h := predict_change A z i (fun _ _ => false) q
      simp only [const,sub_self] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by decide)
    refine ⟨p,?_⟩
    intro q ne
    have h := predict_change A z i (fun _ _ => false) q
    rw [form,form,flip_other _ ne.symm,sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by decide)
  choose p hp using pick
  have small : #(univ.image p) < #free := card_image_le.trans_lt (by simpa using many)
  obtain ⟨q,h,n⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨q,h,funext fun i =>
    hp i q fun eq => n (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)⟩

theorem literal_unused (many : 2 ≤ Fintype.card L) (pos : S.Nonempty)
    (simple : ∀ b ∈ S, IsLiteral (predict A z b)) : ∃ b ∈ S, ∃ j, cut S A b j = 0 := by
  have small : #S < #(S ×ˢ (univ : Finset L)) := by
    rw [card_product,card_univ]
    have := Nat.mul_le_mul_left #S many
    have := card_pos.mpr pos
    omega
  obtain ⟨⟨b,j⟩,h,n⟩ := spare _ small simple
  exact ⟨b,(mem_product.mp h).1,j,n⟩

theorem literal_exact (many : 2 ≤ Fintype.card L) (simple : ∀ b ∈ S, IsLiteral (predict A z b)) :
    share S A z = (1/2 : ℝ)^#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|pos
    · simp [share,h,agrees]
    obtain ⟨b,hb,j,miss⟩ := literal_unused many pos simple
    have eq := pair_share hb miss z
    have sg := (simple _ hb).sign
    unfold IsSign at sg
    simp_rw [sg,and_true] at eq
    change _ = share (S.erase b) A z at eq
    rw [ih _ (erase_ssubset hb) (fun _ h => simple _ (mem_of_mem_erase h))] at eq
    rw [← card_erase_add_one hb,pow_succ]
    linarith

theorem literal_iff (many : 8 ≤ Fintype.card L) :
    share S A z = (1/2 : ℝ)^#S ↔ ∀ b ∈ S, IsLiteral (predict A z b) :=
  ⟨fun eq b hb => literal_of_sign (extremal_signs many eq b hb),literal_exact (by omega)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
