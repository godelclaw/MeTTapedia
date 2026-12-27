import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcForcing

/-!
# An obstruction for arbitrary polynomial border points in every odd characteristic
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]
variable {Q : I → I → I → I → Prop} {H : I → I → I → I → I → I → Prop}

variable [Fintype V] [DecidableEq V]

def Forces (V : Type*) [Fintype V] [DecidableEq V] :=
  ∀ w : Perm V → Bool, Coherent w → ∀ p, Monochrome w p

omit [Field K] in
theorem Forces.all (force : Forces V) (w : Perm V → K) (h : Coherent w) (p : Perm V) :
    Monochrome w p := by
  let f := fun a => decide (a = w p)
  have both : Coherent (f ∘ w) := by
    intro a b c d q
    rcases h a b c d q with ⟨e,g⟩|⟨e,g⟩
    · exact Or.inl ⟨congrArg f e,congrArg f g⟩
    · exact Or.inr ⟨congrArg f e,congrArg f g⟩
  have eq (a : Perm V) (same : (f ∘ w) a = (f ∘ w) p) : w a = w p := by simpa [f] using same
  obtain ⟨a,b,c,d,e,g,q,ha,hb,hc,hd,he,hg⟩ := force _ both p
  exact ⟨a,b,c,d,e,g,q,eq a ha,eq b hb,eq c hc,eq d hd,eq e he,eq g hg⟩

theorem poles (force : Forces V) (B : ValuationSubring F) (c : Perm V → B)
    (u : Fin 2 → V → V → F) (b : Fin 2 → F)
    (exp : Expansion (B.subtype ∘ c) u b)
    (odd : (2 : ResidueField B) ≠ 0)
    (limit : ∀ i, residue B (c i) = signValue (ResidueField B) i) : False := by
  let z := fun p => (parity p : B) * c p
  have reg (p : Perm V) : B.subtype (z p) =
      b 0 * signed (u 0) p + b 1 * signed (u 1) p := by
    have h : B.subtype (c p) = _ := exp p
    rw [Fin.sum_univ_two] at h
    unfold z signed signValue parity
    rw [map_mul,map_intCast,h]
    ring
  have eq (p : Perm V) : residue B (z p) = 1 := by
    unfold z
    rw [map_mul,map_intCast,limit]
    exact signs_square p
  obtain ⟨w,ok,flat,nz⟩ := PlaceArc.residual B z
    ((signed_valid _).scale (b 0)) ((signed_valid _).scale (b 1)) reg eq
  exact impossible odd force.all ok flat nz

theorem excluded (force : Forces V) (odd : (2 : K) ≠ 0) :
    ¬ Border (Fin 2) (signValue K (Y := V)) := by
  intro h
  obtain ⟨B,φ,c,u,b,e,l⟩ := witness h
  apply poles force B c u b e
  · simpa only [map_ofNat] using (map_ne_zero_iff φ φ.injective).mpr odd
  intro p
  rw [l]
  simp [signValue]

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
