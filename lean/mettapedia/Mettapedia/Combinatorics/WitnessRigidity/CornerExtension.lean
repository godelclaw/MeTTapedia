import Mettapedia.Combinatorics.WitnessRigidity.Corners

/-!
# Transport of corners through affine coordinates

A Boolean point in the hull has a well-defined vector of affine
readings. A corner surviving those readings can be lifted by reading
off its signs. Unused latent coordinates are permitted.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {η : Type*} [Fintype η] [DecidableEq η] {R : Finset η → Prop}
  {p : Finset ι → Finset η} {A : ι → Finset η → F} {s : Finset η}

def word (v : ι → F) := univ.filter (fun i => v i = -1)

theorem spin_word {v : ι → F} (h : ∀ i, v i ≠ 0) (i : ι) :
    spin i (word v) = v i := by
  simp only [spin,word,mem_filter,mem_univ,true_and]
  exact (show ∀ z : F, z ≠ 0 → (if z = -1 then -1 else 1) = z by decide) _ (h i)

omit [Fintype ι] in
theorem spin_ext (e : ∀ i, spin i x = spin i y) : x = y := by
  apply ext_bit (K := F)
  intro i
  exact add_left_cancel ((spin_bit i x).symm.trans ((e i).trans (spin_bit i y)))

structure Extension (R : Finset η → Prop) (P : Finset ι → Prop)
    (p : Finset ι → Finset η) (A : ι → Finset η → F) : Prop where
  read : AffineBits F p
  coord : ∀ i, LinearForm (A i)
  left : ∀ x, P x → ∀ i, A i (p x) = spin i x
  exact : ∀ s, R s ↔ ∃ x, P x ∧ ∀ i, A i s = spin i x

omit [Fintype η] [DecidableEq η] in
theorem substitute (h : LinearForm L) (coord : ∀ i, LinearForm (A i)) :
    ∃ M : Finset η → F, LinearForm M ∧
      ∀ s x, (∀ i, A i s = spin i x) → M s = L x := by
  obtain ⟨e,t,g⟩ := affine_signs h
  refine ⟨_,(LinearForm.const e).add
    (LinearForm.sum (U := univ) (u := fun i s => A i s * t i)
      (fun i _ => (coord i).mul_right _)),?_⟩
  intro s x eq
  simp only [eq,g,linear]

omit [Fintype ι] [Fintype η] in
theorem Extension.down (h : Extension R P p A) (hx : P x) : R (p x) :=
  (h.exact _).mpr ⟨x,hx,h.left x hx⟩

omit [Fintype ι] in
theorem Extension.hull (h : Extension R P p A) (hx : Hull P x) :
    Hull R (p x) ∧ ∀ i, A i (p x) = spin i x := by
  constructor
  · intro M hM z
    exact hx _ (hM.comp h.read) (fun _ hw => z _ (h.down hw))
  intro i
  apply sub_eq_zero.mp
  exact hx _ (((h.coord i).comp h.read).sub (spin_linear _))
    (fun z hz => sub_eq_zero.mpr (h.left z hz i))

omit [Fintype ι] in
theorem Extension.reject (h : Extension R P p A) (hx : Hull P x) (bx : ¬ P x) :
    ¬ R (p x) := by
  intro e
  obtain ⟨z,hz,g⟩ := (h.exact _).mp e
  exact bx ((spin_ext (fun i => (g i).symm.trans ((h.hull hx).2 i))) ▸ hz)

theorem Extension.stable (h : Extension R P p A) (g : Stable R) : Stable P := by
  intro x hx bx
  obtain ⟨r,l⟩ := h.hull hx
  obtain ⟨t,⟨bt,i,j,k,hi,hj,hk,rect⟩,lift⟩ := g (p x) r (h.reject hx bx)
  have nz (i) (s) (hs : R s) : A i s ≠ 0 := by
    obtain ⟨z,_,e⟩ := (h.exact _).mp hs
    rw [e]
    exact spin_ne _ _
  have ok (i) : A i t ≠ 0 := lift _ (h.coord i) (nz i) (by rw [l]; exact spin_ne i x)
  let y := word (fun i => A i t)
  have ey (i) : A i t = spin i y := (spin_word ok i).symm
  obtain ⟨a,ha,ea⟩ := (h.exact _).mp hi
  obtain ⟨b,hb,eb⟩ := (h.exact _).mp hj
  obtain ⟨c,hc,ec⟩ := (h.exact _).mp hk
  refine ⟨y,⟨fun hy => bt ((h.exact _).mpr ⟨_,hy,ey⟩),a,b,c,ha,hb,hc,?_⟩,?_⟩
  · intro q
    rw [← ey,← ea,← eb,← ec]
    exact rect.apply (h.coord _)
  intro L hL good live
  obtain ⟨M,hM,e⟩ := substitute hL h.coord
  rw [← e _ _ ey]
  apply lift _ hM _ (by rwa [e _ _ l])
  intro s hs
  obtain ⟨z,hz,eq⟩ := (h.exact _).mp hs
  rw [e _ _ eq]
  exact good _ hz

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
