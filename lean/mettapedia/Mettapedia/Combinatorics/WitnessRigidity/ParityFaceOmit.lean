import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceDensity

/-!
# Even a single safe position determines the answer on every transcript
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable {d : ℕ}

theorem Isolated.square (hp : Alternates p) (h : Isolated p f) : Square f := by
  intro x i j hi hj
  by_cases hx : p x = f x
  · have hn := exchange hp x i hi |>.mp hx
    have hv := h (flip i x) hn j
    rw [Safe,commute] at hv
    exact hi.trans (hv.trans hj.symm)
  exact h x hx j

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem Many.exists_free (h : Many f d) (hd : 0 < d) (x : I → Bool) :
    ∃ i, Safe f x i := by
  obtain ⟨i,hi⟩ := card_pos.mp (hd.trans_le (h x))
  exact ⟨i,(mem_free _ _).mp hi⟩

theorem single_position (hp : Alternates p) (h : Many f d) (hd : 0 < d)
    (he : 2 ^ Fintype.card I * d = (errors p f).card * (Fintype.card I + d)) :
    Transfers (Safe f) (Value f) ∧ Transfers (Value f) (Safe f) := by
  have hh := (equality hp h).mp he
  exact ⟨square_iff.mp (hh.isolated.square hp),reverse (h.exists_free hd)⟩

theorem find_iff (hp : Alternates p) (h : Many f d) (hd : 0 < d)
    (he : 2 ^ Fintype.card I * d = (errors p f).card * (Fintype.card I + d)) (k : ℕ) :
    (∃ t : QueryTree I Bool I k, Solves (Safe f) t) ↔
      (∃ t : QueryTree I Bool Bool k, Solves (Value f) t) := by
  have hh := single_position hp h hd he
  have : Nonempty I := (h.exists_free hd (fun _ => false)).nonempty
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨u,_,hu⟩ := transfer hh.1 ht
    exact ⟨u,hu⟩
  rintro ⟨t,ht⟩
  obtain ⟨u,_,hu⟩ := transfer hh.2 ht
  exact ⟨u,hu⟩

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
