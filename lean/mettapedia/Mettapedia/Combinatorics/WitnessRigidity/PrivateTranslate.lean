import Mettapedia.Combinatorics.WitnessRigidity.PrivateColor

/-!
# Translating a private family gives a logarithmic covering bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section

variable {A L V K : Type*} [Fintype L] [Fintype A]
variable {H : Finset (Finset A)} {e : (A → L) → V} {F : K → Finset V}

/-- A symmetric translation on any nonempty finite alphabet. Its graph
on triples is invariant under every permutation of the three entries. -/
def reflect [Nonempty L] (a b : L) : L :=
  let e := Fintype.equivFin L
  letI : NeZero (Fintype.card L) := ⟨Fintype.card_pos.ne'⟩
  e.symm (-(e a + e b))

theorem reflect_flip [Nonempty L] (a b : L) : reflect (reflect a b) b = a := by
  let : NeZero (Fintype.card L) := ⟨Fintype.card_pos.ne'⟩
  simp [reflect,neg_add_rev]

theorem reflect_swap [Nonempty L] (a b : L) : reflect a b = reflect b a := by
  simp only [reflect,add_comm]

variable [Nonempty L]

def mirror (c y : A → L) (i : A) := reflect (c i) (y i)

omit [Fintype A] in
theorem mirror_flip (c y : A → L) : mirror (mirror c y) y = c :=
  funext fun _ => reflect_flip _ _

omit [Fintype A] in
theorem mirror_injective (c : A → L) : Function.Injective (mirror c) := by
  have hh (y : A → L) : mirror c y = mirror y c := funext fun _ => reflect_swap _ _
  intro y z h
  rw [hh y,hh z] at h
  exact (mirror_flip y c).symm.trans ((congrArg (fun u => mirror u c) h).trans (mirror_flip z c))

theorem mirror_private {U : Finset (A → L)}
    (h : Private (face H) (fun _ _ => (0 : ℕ)) U) (c : A → L) :
    Private (face H) (fun _ _ => (0 : ℕ)) (U.image (mirror c)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨S,d⟩,⟨hs,ha⟩,he⟩ := h x hx
  refine ⟨(S,mirror c x),⟨hs,fun _ _ => rfl⟩,?_⟩
  intro z hz hz' _
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  apply congrArg (mirror c)
  apply he w hw _ le_rfl
  refine ⟨hs,fun i hi => ?_⟩
  have hh : reflect (c i) (w i) = reflect (c i) (x i) := hz'.2 i hi
  rw [reflect_swap (c i) (w i),reflect_swap (c i) (x i)] at hh
  have hv := congrArg (fun u => reflect u (c i)) hh
  rw [reflect_flip,reflect_flip] at hv
  exact hv.trans (ha i hi)

theorem upper (he : Function.Injective e) {m b : ℕ} (hm : 0 < m)
    (hu : Fintype.card (A → L) ≤ m * freeWidth (face H (L := L)) univ)
    (hb : Fintype.card (A → L) ≤ 2^b) :
    ∃ F : Fin (m*(b+1)) → Finset V, Exhausts H e F := by
  obtain ⟨U,_,hp,hw⟩ := width_attained (face H (L := L)) (fun _ _ => (0 : ℕ)) univ
  let B (y : A → L) := U.image (mirror y)
  have hc (y) : (B y).card = freeWidth (face H (L := L)) univ :=
    (card_image_of_injective _ (mirror_injective y)).trans hw
  obtain ⟨c,hc'⟩ := cover B hc hm hu hb
  apply (exhausts_iff he).mpr
  refine ⟨fun i => B (c i),fun y => ?_,fun i => mirror_private hp _⟩
  obtain ⟨i,hi⟩ := hc' y
  obtain ⟨z,hz,hz'⟩ := mem_image.mp hi
  exact ⟨i,mem_image.mpr ⟨z,hz,by rw [← hz',mirror_flip]⟩⟩

theorem from_basis (he : Function.Injective e) (b : A → L)
    {m l : ℕ} (hm : 0 < m)
    (hu : Fintype.card L ^ Fintype.card A ≤ m * (basis H b).card)
    (hl : Fintype.card L ^ Fintype.card A ≤ 2^l) :
    ∃ F : Fin (m*(Fintype.card A+1)*(l+1)) → Finset V, Exhausts H e F := by
  have hb := hu.trans (Nat.mul_le_mul_left m (feasible_size H b))
  rw [← mul_assoc,← Fintype.card_fun] at hb
  rw [← Fintype.card_fun] at hl
  exact upper he (by positivity) hb hl

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
