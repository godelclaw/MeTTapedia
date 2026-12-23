import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateCompatible
import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateSharp

/-!
# Asking just for the indices of an agreeing pair
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
namespace Majority
open Cylinder
variable {J : Type*} [Fintype J]
def pair (v : Vote) (p : Axis × Axis) : Prop := p.1 ≠ p.2 ∧ v p.1 = v p.2
def verdict (v : Vote) (b : Bool) : Prop := wins b v

theorem win_pair (b : Bool) (v : Vote) :
    wins b v ↔ ∃ i j, i ≠ j ∧ v i = b ∧ v j = b := by
  constructor
  · rintro (h|h|h)
    · exact ⟨none,some false,by decide,h⟩
    · exact ⟨none,some true,by decide,h⟩
    exact ⟨some false,some true,by decide,h⟩
  rintro ⟨i,j,h,hi,hj⟩
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> simp_all [wins]

theorem verdict_iff (v : Vote) (b : Bool) : verdict v b ↔ (b = true ↔ wins true v) := by
  cases b
  · simp [verdict,← other,reject]
  simp [verdict]

def agreed (v : Vote) (s : Finset Axis) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, pair v (i,j)

theorem vote_ready (v : Vote) (s : Finset Axis) : Ready verdict v s ↔ agreed v s := by
  constructor
  · rintro ⟨b,hb⟩
    let w : Vote := fun i => if i ∈ s then v i else !b
    have hh := hb w (by intro i hi; simp [w,hi])
    obtain ⟨i,j,h,hi,hj⟩ := (win_pair b w).mp hh
    have hi' : i ∈ s := by by_contra hn; cases b <;> simp [w,hn] at hi
    have hj' : j ∈ s := by by_contra hn; cases b <;> simp [w,hn] at hj
    exact ⟨i,hi',j,hj',h,by simpa [w,hi',hj'] using hi.trans hj.symm⟩
  rintro ⟨i,hi,j,hj,h,hv⟩
  refine ⟨v i,fun w he => (win_pair _ _).mpr ⟨i,j,h,(he i hi).symm,?_⟩⟩
  exact (he j hj).symm.trans hv.symm

theorem pair_ready (v : Vote) (s : Finset Axis) : Ready pair v s ↔ agreed v s := by
  constructor
  · rintro ⟨⟨i,j⟩,hp⟩
    have h : i ≠ j ∧ v i = v j := hp v (fun _ _ => rfl)
    have he (a b : Axis) (hne : a ≠ b)
        (hh : ∀ w : Vote, (∀ k ∈ s, v k = w k) → w a = w b) : a ∈ s := by
      by_contra hn
      let w : Vote := fun k => if k = a then !(v b) else v k
      have hw := hh w (by
        intro k hk
        have hka : k ≠ a := fun e => hn (e ▸ hk)
        simp [w,hka])
      cases hx : v b <;> simp [w,hne.symm,hx] at hw
    exact ⟨i,he i j h.1 (fun w hw => (hp w hw).2),
      j,he j i h.1.symm (fun w hw => (hp w hw).2.symm),h⟩
  rintro ⟨i,hi,j,hj,h,hv⟩
  exact ⟨(i,j),fun w he => ⟨h,(he i hi).symm.trans (hv.trans (he j hj))⟩⟩

theorem both (x : Data J) (s : Finset (Index J)) :
    Ready (verdict ∘ Blocks.decode) x s ↔ Ready (pair ∘ Blocks.decode) x s := by
  rw [Blocks.ready_iff,Blocks.ready_iff,vote_ready,pair_ready]

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
